// CUDA port of gs_sa.cpp (Goethals-Seidel W(4m,k) annealing).
// One GPU thread = one annealing chain. The host builds random starting
// quadruples with the same row-profile rules as gs_sa.cpp (odd m: row weights
// and row sums; even m: also the alternating sums), the kernel anneals each
// chain with in-row swaps (parity-class swaps for even m), and every hit is
// re-checked on the host with an exact summed PAF before it is printed.
//
// Build: nvcc -O3 -arch=native -o gs_sa_cuda gs_sa_cuda.cu
// Usage: gs_sa_cuda K SECONDS CHAINS SEED M [STEPS=2000000]
#include <cuda_runtime.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>

#define MMAX 64
static int M = 29, H = 14, K = 0;
struct Prof { int w[4], s[4]; };
static std::vector<Prof> profs;
static std::vector<std::array<int,4>> stup;

static void build_profiles() {
  std::vector<std::pair<int,int>> o;
  for (int w = 0; w <= M; w++) for (int s = 0; s <= w; s += 1) if ((w - s) % 2 == 0) o.push_back({w, s});
  for (auto a : o) for (auto b : o) for (auto c : o) {
    int w = K - a.first - b.first - c.first;
    int q = K - a.second*a.second - b.second*b.second - c.second*c.second;
    if (w < 0 || w > M || q < 0) continue;
    int s = (int)std::lround(std::sqrt((double)q));
    if (s*s != q || s > w || (w - s) % 2) continue;
    Prof P{{a.first, b.first, c.first, w}, {a.second, b.second, c.second, s}};
    // optional GS_ZMIN: keep only profiles whose most-zero row has >= GS_ZMIN zeros
    static int zmin = getenv("GS_ZMIN") ? atoi(getenv("GS_ZMIN")) : 0;
    int zmax = 0; for (int r = 0; r < 4; r++) zmax = std::max(zmax, M - P.w[r]);
    if (zmax < zmin) continue;
    profs.push_back(P);
  }
}
static void build_stuples() {
  int r = (int)std::sqrt((double)K) + 1;
  for (int a = 0; a <= r; a++) for (int b = 0; b <= r; b++) for (int c = 0; c <= r; c++) {
    int q = K - a*a - b*b - c*c; if (q < 0) continue;
    int d = (int)std::lround(std::sqrt((double)q)); if (d*d != q) continue;
    stup.push_back({a, b, c, d});
  }
}
static void fill(signed char *row, int stride, int len, int w, int s, std::mt19937_64 &g) {
  std::vector<int> v(len, 0);
  int np = (w + s) / 2, nm = (w - s) / 2;
  for (int i = 0; i < np; i++) v[i] = 1;
  for (int i = np; i < np + nm; i++) v[i] = -1;
  std::shuffle(v.begin(), v.end(), g);
  for (int i = 0; i < len; i++) row[i * stride] = (signed char)v[i];
}
// one random start; returns false if the sampled profile is infeasible
static bool init_chain(signed char *x, std::mt19937_64 &g) {
  if (M % 2) {
    const Prof &P = profs[g() % profs.size()];
    for (int r = 0; r < 4; r++) fill(x + r*MMAX, 1, M, P.w[r], (g() & 1) ? P.s[r] : -P.s[r], g);
    return true;
  }
  const auto &st = stup[g() % stup.size()];
  const auto &at = stup[g() % stup.size()];
  int wr[4], tot = 0;
  for (int r = 0; r < 4; r++) { if ((st[r] - at[r]) % 2) return false; wr[r] = std::max(st[r], at[r]); tot += wr[r]; }
  int R = K - tot;
  if (R < 0 || R % 2) return false;
  int guard = 0;
  while (R > 0) { int r = g() % 4; if (wr[r] + 2 <= M) { wr[r] += 2; R -= 2; } if (++guard > 100000) return false; }
  int Hm = M / 2;
  for (int r = 0; r < 4; r++) {
    int ss = ((g() & 1) ? 1 : -1) * st[r], aa = ((g() & 1) ? 1 : -1) * at[r];
    int e = (ss + aa) / 2, o = (ss - aa) / 2;
    int lo = std::max(std::abs(e), wr[r] - Hm), hi = std::min(Hm, wr[r] - std::abs(o));
    std::vector<int> cand;
    for (int we = lo; we <= hi; we++) if ((we - e) % 2 == 0 && ((wr[r] - we) - o) % 2 == 0) cand.push_back(we);
    if (cand.empty()) return false;
    int we = cand[g() % cand.size()];
    fill(x + r*MMAX, 2, Hm, we, e, g);
    fill(x + r*MMAX + 1, 2, Hm, wr[r] - we, o, g);
  }
  return true;
}
static long long exact_cost(const signed char *x) {
  long long E = 0;
  for (int s = 1; s <= H; s++) {
    long long t = 0;
    for (int r = 0; r < 4; r++) for (int i = 0; i < M; i++) t += x[r*MMAX+i] * x[r*MMAX+(i+s)%M];
    E += t * t;
  }
  return E;
}

__device__ __forceinline__ unsigned long long xs64(unsigned long long &s) {
  s ^= s >> 12; s ^= s << 25; s ^= s >> 27; return s * 2685821657736338717ULL;
}
__global__ void anneal(signed char *X, long long *Eout, int *found, int nch, int M, int H,
                       long long steps, float T0, float T1, unsigned long long seed) {
  int id = blockIdx.x * blockDim.x + threadIdx.x;
  if (id >= nch) return;
  unsigned long long rs = seed ^ (0x9E3779B97F4A7C15ULL * (id + 1));
  for (int q = 0; q < 4; q++) xs64(rs);
  signed char x[4][MMAX];
  int S[MMAX / 2 + 1], d[MMAX / 2 + 1];
  for (int r = 0; r < 4; r++) for (int i = 0; i < M; i++) x[r][i] = X[(long long)id*4*MMAX + r*MMAX + i];
  long long E = 0;
  for (int s = 1; s <= H; s++) {
    int t = 0;
    for (int r = 0; r < 4; r++) for (int i = 0; i < M; i++) { int u = i + s; if (u >= M) u -= M; t += x[r][i] * x[r][u]; }
    S[s] = t; E += (long long)t * t;
  }
  bool even = (M % 2 == 0);
  float T = T0, alpha = powf(T1 / T0, 1.0f / (float)steps);
  for (long long step = 0; step < steps && E > 0; step++) {
    if ((step & 4095) == 0 && *(volatile int *)found) break;
    unsigned long long rv = xs64(rs);
    int r = rv & 3;
    int i = (int)(((rv >> 8) & 0xFFFFFF) * (unsigned long long)M >> 24);
    int j = (int)(((rv >> 32) & 0xFFFFFF) * (unsigned long long)M >> 24);
    if (even && ((i ^ j) & 1)) j ^= 1;
    T *= alpha;
    int a = x[r][i], b = x[r][j];
    if (a == b) continue;
    int dd = b - a;
    int dist = abs(i - j); if (dist > H) dist = M - dist;
    long long dE = 0;
    for (int s = 1; s <= H; s++) {
      int ip = i + s; if (ip >= M) ip -= M;
      int im = i - s; if (im < 0) im += M;
      int jp = j + s; if (jp >= M) jp -= M;
      int jm = j - s; if (jm < 0) jm += M;
      int D = dd * (x[r][ip] + x[r][im] - x[r][jp] - x[r][jm]);
      if (dist == s) D -= (2 * s == M) ? 2 * dd * dd : dd * dd;
      d[s] = D;
      dE += (long long)D * (2 * S[s] + D);
    }
    if (dE <= 0) {
    } else {
      float u = (float)((xs64(rs) >> 40) * (1.0 / 16777216.0));
      if (u >= __expf(-(float)dE / T)) continue;
    }
    x[r][i] = b; x[r][j] = a;
    for (int s = 1; s <= H; s++) S[s] += d[s];
    E += dE;
  }
  Eout[id] = E;
  if (E == 0) {
    atomicExch(found, 1);
    for (int r = 0; r < 4; r++) for (int q = 0; q < M; q++) X[(long long)id*4*MMAX + r*MMAX + q] = x[r][q];
  }
}

int main(int argc, char **argv) {
  if (argc < 6) { fprintf(stderr, "usage: gs_sa_cuda K SECONDS CHAINS SEED M [STEPS]\n"); return 1; }
  K = atoi(argv[1]); double secs = atof(argv[2]); int nch = atoi(argv[3]);
  unsigned long long seed = strtoull(argv[4], 0, 10); M = atoi(argv[5]); H = M / 2;
  long long steps = argc > 6 ? atoll(argv[6]) : 2000000;
  if (M > MMAX) return 1;
  if (M % 2) build_profiles(); else build_stuples();
  if ((M % 2 && profs.empty()) || (M % 2 == 0 && stup.empty())) { printf("NOPROFILE k=%d\n", K); return 0; }
  std::mt19937_64 g(seed * 1000003ULL + 17);
  size_t bytes = (size_t)nch * 4 * MMAX;
  std::vector<signed char> hx(bytes, 0);
  std::vector<long long> hE(nch);
  signed char *dX; long long *dE; int *dF;
  cudaMalloc(&dX, bytes); cudaMalloc(&dE, nch * sizeof(long long)); cudaMalloc(&dF, sizeof(int));
  cudaMemset(dF, 0, sizeof(int));
  auto t0 = std::chrono::steady_clock::now();
  long long chains_done = 0, best = 1LL << 60; int batch = 0; bool ok = false;
  while (!ok) {
    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (el > secs) break;
    std::fill(hx.begin(), hx.end(), 0);
    for (int c = 0; c < nch; c++) { while (!init_chain(&hx[(size_t)c*4*MMAX], g)) {} }
    cudaMemcpy(dX, hx.data(), bytes, cudaMemcpyHostToDevice);
    anneal<<<(nch + 127) / 128, 128>>>(dX, dE, dF, nch, M, H, steps, 12.0f, 0.4f, seed * 7919ULL + batch);
    cudaError_t e = cudaDeviceSynchronize();
    if (e != cudaSuccess) { fprintf(stderr, "CUDA error %s\n", cudaGetErrorString(e)); return 2; }
    cudaMemcpy(hE.data(), dE, nch * sizeof(long long), cudaMemcpyDeviceToHost);
    cudaMemcpy(hx.data(), dX, bytes, cudaMemcpyDeviceToHost);
    chains_done += nch; batch++;
    for (int c = 0; c < nch && !ok; c++) {
      best = std::min(best, hE[c]);
      if (hE[c] != 0) continue;
      const signed char *x = &hx[(size_t)c*4*MMAX];
      long long p0 = 0; for (int r = 0; r < 4; r++) for (int i = 0; i < M; i++) p0 += x[r*MMAX+i]*x[r*MMAX+i];
      if (exact_cost(x) == 0 && p0 == K) {
        ok = true;
        printf("WITNESS %d %d\n", M, K);
        for (int r = 0; r < 4; r++) for (int i = 0; i < M; i++) printf("%d%c", x[r*MMAX+i], i + 1 < M ? ' ' : '\n');
      } else fprintf(stderr, "FALSE HIT chain %d\n", c);
    }
    cudaMemset(dF, 0, sizeof(int));
  }
  double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
  printf("DONE k=%d m=%d found=%d chains=%lld batches=%d best=%lld secs=%.1f\n", K, M, (int)ok, chains_done, batch, best, el);
  fflush(stdout);
  return 0;
}
