// OpenMP simulated annealing for Goethals-Seidel
// W(4m, k) quadruples of {0,+1,-1} circulant sequences of length m.
//
// Even m is supported. For even m the cost also contains the
// self-paired shift s = m/2, and each restart fixes, per row, the sums over
// even and odd positions (e_r, o_r) with
//     sum_r (e_r + o_r)^2 = k   (row sums, evaluate at z = 1)
//     sum_r (e_r - o_r)^2 = k   (alternating sums, evaluate at z = -1),
// both necessary for a GS quadruple. Moves swap two unequal entries at
// positions of equal parity, so e_r, o_r and the per-class weights stay fixed.
//
// Each restart fixes a row profile (w_r, s_r): row weights summing to k and
// row sums with s_1^2+s_2^2+s_3^2+s_4^2 = k (necessary: multiply by J).
// Moves swap two unequal entries inside one row, so every row keeps its
// weight and sum; PAF(0) = k is therefore automatic and the cost is
//     E = sum_{s=1}^{(m-1)/2} (PAF_A(s)+PAF_B(s)+PAF_C(s)+PAF_D(s))^2 .
// The PAF change of a swap is computed in O(m/2). E = 0 is a W(4m,k); every
// hit is re-checked from scratch (exact summed PAF) before it is printed.
//
// Optional pattern per row: g (general), y (symmetric x_j = x_{-j}),
// k (skew x_j = -x_{-j}, x_0 = 0). Sym/skew rows move by orbit swaps.
//
// Build: g++ -O3 -march=native -fopenmp -o gs_sa gs_sa.cpp
// Usage: gs_sa K SECONDS THREADS SEED [M=29] [PATTERN=gggg] [STEPS=4000000]
// Output lines: "WITNESS m k" followed by 4 lines of entries.
#include <omp.h>

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <vector>

static int M = 29, H = 14, K = 0;
static std::string PAT = "gggg";

struct Prof { int w[4], s[4]; };

static std::vector<Prof> all_profiles() {
  // all (w_r, s_r) with sum w = K, sum s^2 = K, |s|<=w, parity, pattern rules
  std::vector<Prof> out;
  std::vector<std::pair<int,int>> opts[4];
  for (int r = 0; r < 4; r++) {
    char p = PAT[r];
    for (int w = 0; w <= M; w++)
      for (int s = -w; s <= w; s += 2) {
        if (p == 'k') { if (s != 0 || w % 2) continue; }
        if (p == 'y') {  // sym: weight parity = centre, sum parity = centre
          if (((w % 2) + 2) % 2 != ((s % 2) + 2) % 2) continue;
        }
        if (s < 0) continue;  // sign of a whole row is a symmetry
        opts[r].push_back({w, s});
      }
  }
  for (auto a : opts[0]) for (auto b : opts[1]) for (auto c : opts[2]) {
    int w = K - a.first - b.first - c.first;
    int q = K - a.second * a.second - b.second * b.second - c.second * c.second;
    if (w < 0 || w > M || q < 0) continue;
    int s = (int)std::lround(std::sqrt((double)q));
    if (s * s != q) continue;
    for (auto d : opts[3])
      if (d.first == w && d.second == s) {
        Prof P; P.w[0]=a.first; P.w[1]=b.first; P.w[2]=c.first; P.w[3]=w;
        P.s[0]=a.second; P.s[1]=b.second; P.s[2]=c.second; P.s[3]=s;
        // optional GS_ZMIN: keep only profiles whose most-zero row has >= GS_ZMIN zeros
        static int zmin = getenv("GS_ZMIN") ? atoi(getenv("GS_ZMIN")) : 0;
        int zmax = 0; for (int r = 0; r < 4; r++) zmax = std::max(zmax, M - P.w[r]);
        if (zmax < zmin) continue;
        out.push_back(P);
      }
  }
  return out;
}

static long long exact_cost(int x[4][64], long long *S) {
  long long E = 0;
  for (int s = 1; s <= H; s++) {
    long long t = 0;
    for (int r = 0; r < 4; r++)
      for (int i = 0; i < M; i++) t += x[r][i] * x[r][(i + s) % M];
    if (S) S[s] = t;
    E += t * t;
  }
  return E;
}

// Fill row with a pattern-respecting random sequence of weight w, sum s.
static bool fill_row(int *row, char p, int w, int s, std::mt19937_64 &g) {
  for (int i = 0; i < M; i++) row[i] = 0;
  if (p == 'g') {
    int np = (w + s) / 2, nm = (w - s) / 2;
    std::vector<int> v(M, 0);
    for (int i = 0; i < np; i++) v[i] = 1;
    for (int i = np; i < np + nm; i++) v[i] = -1;
    std::shuffle(v.begin(), v.end(), g);
    for (int i = 0; i < M; i++) row[i] = v[i];
    return true;
  }
  if (p == 'k') {  // half entries 1..H, values +-1/0, weight w/2 there
    std::vector<int> v(H, 0);
    for (int i = 0; i < w / 2; i++) v[i] = (g() & 1) ? 1 : -1;
    std::shuffle(v.begin(), v.end(), g);
    for (int i = 1; i <= H; i++) { row[i] = v[i-1]; row[M-i] = -v[i-1]; }
    return true;
  }
  // sym: centre c, half sum (s-c)/2, half weight (w-|c|)/2
  int c = (w % 2) ? ((s - 1) % 2 == 0 ? 1 : -1) : 0;
  // choose c=+1 or -1 for odd w so that (s-c)/2 works; try both randomly
  if (w % 2) c = (g() & 1) ? 1 : -1;
  int hw = (w - std::abs(c)) / 2, hs2 = s - c;
  if (hs2 % 2) return false;
  int hs = hs2 / 2;
  if (std::abs(hs) > hw || (hw + hs) % 2) return false;
  int np = (hw + hs) / 2, nm = (hw - hs) / 2;
  std::vector<int> v(H, 0);
  for (int i = 0; i < np; i++) v[i] = 1;
  for (int i = np; i < np + nm; i++) v[i] = -1;
  std::shuffle(v.begin(), v.end(), g);
  row[0] = c;
  for (int i = 1; i <= H; i++) { row[i] = v[i-1]; row[M-i] = v[i-1]; }
  return true;
}

int main(int argc, char **argv) {
  if (argc < 5) { fprintf(stderr, "usage\n"); return 1; }
  K = atoi(argv[1]);
  double secs = atof(argv[2]);
  int threads = atoi(argv[3]);
  unsigned long long seed = strtoull(argv[4], 0, 10);
  if (argc > 5) M = atoi(argv[5]);
  H = M / 2;  // odd M: (M-1)/2; even M: includes self-paired shift M/2
  if (argc > 6) PAT = argv[6];
  long long STEPS = argc > 7 ? atoll(argv[7]) : 4000000;
  const bool EVEN = (M % 2 == 0);
  if (EVEN) PAT = "gggg";
  std::vector<Prof> profs;
  std::vector<std::array<int,4>> stup;  // even M: nonneg 4-tuples with sum of squares K
  if (EVEN) {
    int r = (int)std::sqrt((double)K) + 1;
    for (int a = 0; a <= r; a++) for (int b = 0; b <= r; b++) for (int c = 0; c <= r; c++) {
      int q = K - a*a - b*b - c*c; if (q < 0) continue;
      int d = (int)std::lround(std::sqrt((double)q)); if (d*d != q) continue;
      stup.push_back({a, b, c, d});
    }
    Prof P{}; profs.push_back(P);  // placeholder so the empty check passes
  } else {
    profs = all_profiles();
  }
  fprintf(stderr, "k=%d m=%d pattern=%s profiles=%zu stuples=%zu\n", K, M, PAT.c_str(), profs.size(), stup.size());
  if (EVEN && K > 0 && stup.empty()) profs.clear();
  if (profs.empty()) { printf("NOPROFILE k=%d pattern=%s\n", K, PAT.c_str()); return 0; }
  std::atomic<bool> found(false);
  std::atomic<long long> restarts(0);
  std::atomic<long long> best(1LL << 60);
  auto t0 = std::chrono::steady_clock::now();
#pragma omp parallel num_threads(threads)
  {
    std::mt19937_64 g(seed * 1000003ULL + omp_get_thread_num() * 7919ULL + 1);
    std::uniform_real_distribution<double> U(0.0, 1.0);
    int x[4][64];
    long long S[64];
    while (!found.load()) {
      double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
      if (el > secs) break;
      const Prof &P = profs[g() % profs.size()];
      bool ok = true;
      if (EVEN) {
        // sample (s_r), (a_r), weights, class splits; fill each parity class
        const auto &st = stup[g() % stup.size()];
        const auto &at = stup[g() % stup.size()];
        int sr[4], ar[4], wr[4], tot = 0;
        for (int r = 0; r < 4; r++) {
          sr[r] = st[r]; ar[r] = at[r];
          if ((sr[r] - ar[r]) % 2) ok = false;
          wr[r] = std::max(sr[r], ar[r]); tot += wr[r];
        }
        int R = K - tot;
        if (!ok || R < 0 || R % 2) continue;
        while (R > 0) {
          int r = g() % 4;
          if (wr[r] + 2 <= M) { wr[r] += 2; R -= 2; }
        }
        for (int r = 0; r < 4 && ok; r++) {
          int sg = (g() & 1) ? 1 : -1, ag = (g() & 1) ? 1 : -1;
          int ss = sg * sr[r], aa = ag * ar[r];
          int e = (ss + aa) / 2, o = (ss - aa) / 2, Hm = M / 2;
          // weights we + wo = wr, we >= |e|, wo >= |o|, parity, <= M/2
          int lo = std::max(std::abs(e), wr[r] - Hm), hi = std::min(Hm, wr[r] - std::abs(o));
          std::vector<int> cand;
          for (int we = lo; we <= hi; we++)
            if ((we - e) % 2 == 0 && ((wr[r] - we) - o) % 2 == 0) cand.push_back(we);
          if (cand.empty()) { ok = false; break; }
          int we = cand[g() % cand.size()], wo = wr[r] - we;
          for (int cls = 0; cls < 2; cls++) {
            int w = cls ? wo : we, sm = cls ? o : e;
            int np = (w + sm) / 2, nm = (w - sm) / 2;
            std::vector<int> v(Hm, 0);
            for (int i = 0; i < np; i++) v[i] = 1;
            for (int i = np; i < np + nm; i++) v[i] = -1;
            std::shuffle(v.begin(), v.end(), g);
            for (int i = 0; i < Hm; i++) x[r][2 * i + cls] = v[i];
          }
        }
        if (!ok) continue;
      }
      for (int r = 0; r < 4 && ok && !EVEN; r++) {
        int s = P.s[r];
        if (PAT[r] != 'k' && (g() & 1)) s = -s;
        ok = fill_row(x[r], PAT[r], P.w[r], s, g);
        if (!ok) ok = fill_row(x[r], PAT[r], P.w[r], -s, g);
        if (!ok) ok = fill_row(x[r], PAT[r], P.w[r], s, g);
      }
      if (!ok) continue;
      // rows that can move: need two distinct values (general) or orbits
      long long E = exact_cost(x, S);
      double T = 12.0, Tend = 0.4;
      double alpha = std::pow(Tend / T, 1.0 / (double)STEPS);
      long long bestE = E;
      long long d[64];
      for (long long step = 0; step < STEPS && E > 0; step++) {
        int r = g() % 4;
        char p = PAT[r];
        int *row = x[r];
        long long dE = 0;
        if (p == 'g') {
          int i = g() % M, j = g() % M;
          if (EVEN && ((i ^ j) & 1)) j ^= 1;  // keep parity class (M even)
          int a = row[i], b = row[j];
          if (a == b) { T *= alpha; continue; }
          int dd = b - a;
          int dist = std::abs(i - j); if (dist > H) dist = M - dist;
          for (int s = 1; s <= H; s++) {
            int ip = i + s; if (ip >= M) ip -= M;
            int im = i - s; if (im < 0) im += M;
            int jp = j + s; if (jp >= M) jp -= M;
            int jm = j - s; if (jm < 0) jm += M;
            long long D = (long long)dd * (row[ip] + row[im] - row[jp] - row[jm]);
            if (dist == s) D -= (2 * s == M) ? 2 * dd * dd : dd * dd;
            d[s] = D;
            dE += D * (2 * S[s] + D);
          }
          if (dE <= 0 || U(g) < std::exp(-dE / T)) {
            row[i] = b; row[j] = a;
            for (int s = 1; s <= H; s++) S[s] += d[s];
            E += dE;
          }
        } else {
          // orbit swap: pick half-indices i,j in 0..H (sym) or 1..H (skew), swap
          // orbit values; recompute delta by brute force on this row (cheap).
          int lo = (p == 'k') ? 1 : 0;
          int i = lo + g() % (H + 1 - lo), j = lo + g() % (H + 1 - lo);
          if (i == j || row[i] == row[j]) { T *= alpha; continue; }
          if (p == 'y' && (i == 0 || j == 0)) {  // centre swap changes weight split
            T *= alpha; continue;
          }
          int old[64];
          memcpy(old, row, sizeof(int) * M);
          int vi = row[i], vj = row[j];
          row[i] = vj; row[M - i] = (p == 'k') ? -vj : vj;
          row[j] = vi; row[M - j] = (p == 'k') ? -vi : vi;
          for (int s = 1; s <= H; s++) {
            long long a0 = 0, a1 = 0;
            for (int t = 0; t < M; t++) {
              int u = t + s; if (u >= M) u -= M;
              a0 += old[t] * old[u];
              a1 += row[t] * row[u];
            }
            d[s] = a1 - a0;
            dE += d[s] * (2 * S[s] + d[s]);
          }
          if (dE <= 0 || U(g) < std::exp(-dE / T)) {
            for (int s = 1; s <= H; s++) S[s] += d[s];
            E += dE;
          } else {
            memcpy(row, old, sizeof(int) * M);
          }
        }
        T *= alpha;
        if (E < bestE) bestE = E;
      }
      restarts++;
      if (restarts.load() % 997 == 1) {
        long long chk = exact_cost(x, nullptr);
        if (chk != E) {
#pragma omp critical
          fprintf(stderr, "INCREMENTAL MISMATCH E=%lld exact=%lld\n", E, chk);
        }
      }
      long long b = best.load();
      while (bestE < b && !best.compare_exchange_weak(b, bestE)) {}
      if (E == 0) {
        long long S2[64];
        long long Ex = exact_cost(x, S2);
        int w = 0; long long p0 = 0;
        for (int r = 0; r < 4; r++) for (int i = 0; i < M; i++) { w += x[r][i] != 0; p0 += x[r][i] * x[r][i]; }
        if (Ex == 0 && p0 == K) {
#pragma omp critical
          {
            if (!found.load()) {
              found = true;
              printf("WITNESS %d %d\n", M, K);
              for (int r = 0; r < 4; r++) {
                for (int i = 0; i < M; i++) printf("%d%c", x[r][i], i + 1 < M ? ' ' : '\n');
              }
              fflush(stdout);
            }
          }
        }
      }
    }
  }
  double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
  printf("DONE k=%d pattern=%s found=%d restarts=%lld best=%lld secs=%.1f\n", K, PAT.c_str(),
         (int)found.load(), restarts.load(), best.load(), el);
  return 0;
}
