#!/usr/bin/env python3
"""Independent exact-integer CPU checker for weighing and Schur witnesses.

Pure Python, no numpy, no floats. Usage:

  check_witness.py schur FILE        # FILE: first line "N r", then N colors (0..r-1) for 1..N
  check_witness.py cw FILE           # FILE: first line "n k", then n entries in {-1,0,1}
  check_witness.py gs FILE           # FILE: first line "m k", then 4 lines of m entries in {-1,0,1}

Exit code 0 iff the witness is valid.
"""
import sys


def ints(path):
    with open(path) as f:
        return [int(t) for t in f.read().split()]


def check_schur(path):
    v = ints(path)
    n, r, col = v[0], v[1], v[2:]
    assert len(col) == n, f"expected {n} colors, got {len(col)}"
    assert all(0 <= c < r for c in col), "color out of range"
    bad = 0
    for x in range(1, n + 1):
        for y in range(x, n + 1 - x):
            if col[x - 1] == col[y - 1] == col[x + y - 1]:
                bad += 1
                if bad <= 5:
                    print(f"  monochromatic: {x}+{y}={x + y} color {col[x - 1]}")
    print(f"schur: N={n} r={r} colors_used={len(set(col))} monochromatic_triples={bad}")
    if bad == 0:
        print(f"VALID: [1,{n}] splits into {r} sum-free sets, so S({r}) >= {n}")
    return bad == 0


def paf(a, s):
    n = len(a)
    return sum(a[i] * a[(i + s) % n] for i in range(n))


def circulant(a):
    n = len(a)
    return [[a[(j - i) % n] for j in range(n)] for i in range(n)]


def gram_is_kI(W, k):
    n = len(W)
    for i in range(n):
        for j in range(n):
            g = sum(W[i][t] * W[j][t] for t in range(n))
            if g != (k if i == j else 0):
                print(f"  (W W^T)[{i}][{j}] = {g}")
                return False
    return True


def check_cw(path):
    v = ints(path)
    n, k, a = v[0], v[1], v[2:]
    assert len(a) == n and all(x in (-1, 0, 1) for x in a)
    w = sum(x * x for x in a)
    ok = w == k and all(paf(a, s) == 0 for s in range(1, n))
    ok = ok and gram_is_kI(circulant(a), k)
    print(f"cw: n={n} k={k} weight={w} valid={ok}")
    if ok:
        print(f"VALID: explicit CW({n},{k})")
    return ok


def check_gs(path):
    v = ints(path)
    m, k, flat = v[0], v[1], v[2:]
    assert len(flat) == 4 * m and all(x in (-1, 0, 1) for x in flat)
    A, B, C, D = (flat[i * m:(i + 1) * m] for i in range(4))
    w = sum(x * x for x in flat)
    pafsum = [sum(paf(X, s) for X in (A, B, C, D)) for s in range(1, m)]
    ok = w == k and all(p == 0 for p in pafsum)
    # Goethals-Seidel array with back-circulant R
    cA, cB, cC, cD = (circulant(X) for X in (A, B, C, D))
    R = [[1 if i + j == m - 1 else 0 for j in range(m)] for i in range(m)]

    def mul(X, Y):
        return [[sum(X[i][t] * Y[t][j] for t in range(m)) for j in range(m)] for i in range(m)]

    def neg(X):
        return [[-x for x in row] for row in X]

    def T(X):
        return [list(r) for r in zip(*X)]

    BR, CR, DR = mul(cB, R), mul(cC, R), mul(cD, R)
    BtR, CtR, DtR = mul(T(cB), R), mul(T(cC), R), mul(T(cD), R)
    blocks = [
        [cA, BR, CR, DR],
        [neg(BR), cA, DtR, neg(CtR)],
        [neg(CR), neg(DtR), cA, BtR],
        [neg(DR), CtR, neg(BtR), cA],
    ]
    W = []
    for br in blocks:
        for i in range(m):
            row = []
            for blk in br:
                row.extend(blk[i])
            W.append(row)
    ok = ok and gram_is_kI(W, k)
    print(f"gs: m={m} n={4 * m} k={k} weight={w} valid={ok}")
    if ok:
        print(f"VALID: explicit W({4 * m},{k}) via Goethals-Seidel")
    return ok


if __name__ == "__main__":
    kind, path = sys.argv[1], sys.argv[2]
    ok = {"schur": check_schur, "cw": check_cw, "gs": check_gs}[kind](path)
    sys.exit(0 if ok else 1)
