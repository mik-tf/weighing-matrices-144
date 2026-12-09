#!/usr/bin/env python3
"""Second check of the Goethals-Seidel witnesses, by a different method.

Reads the same bundle data/gs-witnesses.txt as gs_certificate.py (a copy of
the witness files witnesses/*/GS<m>_<k>.txt) and builds, for every quadruple
with m in {29, 31, 33, 34, 35} and k >= 1, the full 4m x 4m Goethals-Seidel matrix
    [[ A,    BR,    CR,    DR  ],
     [-BR,   A,     D^T R, -C^T R],
     [-CR,  -D^T R, A,     B^T R],
     [-DR,   C^T R, -B^T R, A   ]]
from the circulants A, B, C, D and the back-identity R, and checks
W W^T = k I entry by entry in exact integers. Prints a text summary.
"""
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
BUNDLE = os.path.normpath(os.path.join(HERE, "..", "data", "gs-witnesses.txt"))


def load():
    """Quadruples from data/gs-witnesses.txt, a copy of ../witnesses/*/GS<m>_<k>.txt."""
    v = [int(t) for t in open(BUNDLE).read().split()]
    out, i = {}, 0
    while i < len(v):
        m, k = v[i], v[i + 1]
        out[(m, k)] = [v[i + 2 + j * m:i + 2 + (j + 1) * m] for j in range(4)]
        i += 2 + 4 * m
    return out


def circ(r):
    m = len(r)
    return [[r[(j - i) % m] for j in range(m)] for i in range(m)]


def mul(X, Y):
    Yt = list(zip(*Y))
    return [[sum(a * b for a, b in zip(row, col)) for col in Yt] for row in X]


def T(X):
    return [list(c) for c in zip(*X)]


def neg(X):
    return [[-x for x in row] for row in X]


def gs(rows):
    m = len(rows[0])
    A, B, C, D = (circ(r) for r in rows)
    R = [[1 if i + j == m - 1 else 0 for j in range(m)] for i in range(m)]
    BR, CR, DR = mul(B, R), mul(C, R), mul(D, R)
    DtR, CtR, BtR = mul(T(D), R), mul(T(C), R), mul(T(B), R)
    blocks = [[A, BR, CR, DR],
              [neg(BR), A, DtR, neg(CtR)],
              [neg(CR), neg(DtR), A, BtR],
              [neg(DR), CtR, neg(BtR), A]]
    return [sum((blocks[bi][bj][i] for bj in range(4)), []) for bi in range(4) for i in range(m)]


EXPECTED = {116: 116, 124: 124, 132: 132, 136: 135, 140: 139}


def main():
    wit = load()
    seen, bad = {}, []
    for m in (29, 31, 33, 34, 35):
        for k in range(1, 4 * m + 1):
            if (m, k) not in wit:
                continue
            rows = wit[(m, k)]
            W = gs(rows)
            n = 4 * m
            G = mul(W, T(W))
            okk = all(G[i][j] == (k if i == j else 0) for i in range(n) for j in range(n))
            okk = okk and all(x in (-1, 0, 1) for r in W for x in r)
            if okk:
                seen[n] = seen.get(n, 0) + 1
            else:
                bad.append((n, k))
    for n in sorted(seen):
        print("order %d: %d Goethals-Seidel matrices with W W^T = kI" % (n, seen[n]))
    print("total: %d" % sum(seen.values()))
    print("failures: %d" % len(bad))
    if {n: seen.get(n, 0) for n in EXPECTED} != EXPECTED:
        print("unexpected per-order counts, expected %s" % EXPECTED)
        return 1
    return 0 if seen and not bad else 1


if __name__ == "__main__":
    sys.exit(main())
