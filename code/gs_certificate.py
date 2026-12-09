#!/usr/bin/env python3
"""Exact certificate for the Goethals-Seidel witnesses of the paper.

For every order n = 4m with m in {29, 31, 33, 34, 35} and every weight k with
1 <= k <= n (k = 0 is the zero matrix), except k = n - 1 at orders 136 and
140 (m = 34 and m = 35, where Paley-type matrices are used), find its quadruple in data/gs-witnesses.txt and check in exact integer
arithmetic that the four ternary rows have summed periodic autocorrelation
k at shift 0 and 0 at every other shift. A malformed bundle, or an entry at one
of these five orders with a weight outside the list above, is an error; any
entry at another order would be ignored. Writes a JSON summary.

Usage: gs_certificate.py [--out FILE]   (default: print the JSON to stdout)
"""
import json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
BUNDLE = os.path.normpath(os.path.join(HERE, "..", "data", "gs-witnesses.txt"))


def load():
    """Quadruples from data/gs-witnesses.txt; a repeated (m, k) is an error."""
    v = [int(t) for t in open(BUNDLE).read().split()]
    out, i = {}, 0
    while i < len(v):
        if i + 2 > len(v):
            sys.exit("truncated bundle")
        m, k = v[i], v[i + 1]
        if m < 1 or i + 2 + 4 * m > len(v):
            sys.exit(f"truncated or malformed entry for m={m}, k={k}")
        if (m, k) in out:
            sys.exit(f"duplicate witness for m={m}, k={k}")
        out[(m, k)] = [v[i + 2 + j * m:i + 2 + (j + 1) * m] for j in range(4)]
        i += 2 + 4 * m
    return out
ORDERS = (29, 31, 33, 34, 35)


def ok(m, k, rows):
    if any(x not in (-1, 0, 1) for r in rows for x in r):
        return False
    for s in range(m):
        t = sum(r[i] * r[(i + s) % m] for r in rows for i in range(m))
        if t != (k if s == 0 else 0):
            return False
    return True


def main():
    out = None
    if "--out" in sys.argv:
        i = sys.argv.index("--out")
        if i + 1 >= len(sys.argv):
            print(__doc__.strip().splitlines()[-1], file=sys.stderr)
            return 2
        out = sys.argv[i + 1]
    wit = load()
    res = {}
    for (m, k) in sorted(wit):
        if m in ORDERS and not (1 <= k <= 4 * m and not (m in (34, 35) and k == 4 * m - 1)):
            sys.exit(f"unexpected entry m={m}, k={k}")
    for m in ORDERS:
        n = 4 * m
        skip = {n - 1} if m in (34, 35) else set()
        good, missing = [], []
        for k in range(1, n + 1):
            if k in skip:
                continue
            found = (m, k) in wit and ok(m, k, wit[(m, k)])
            (good if found else missing).append(k)
        res[str(n)] = {"m": m, "checked": len(good), "missing": missing, "paley": sorted(skip)}
    total = sum(v["checked"] for v in res.values())
    summary = {"orders": res, "gs_witnesses_checked": total,
               "all_present": total > 0 and all(not v["missing"] for v in res.values())}
    text = json.dumps(summary, indent=1, sort_keys=True) + "\n"
    if out is None:
        sys.stdout.write(text)
    else:
        with open(out, "w") as f:
            f.write(text)
    return 0 if summary["all_present"] else 1


if __name__ == "__main__":
    sys.exit(main())
