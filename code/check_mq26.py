"""Independent exact check of the MQ26 data: for every n = 0 mod 4, n <= 108,
and every 1 <= k <= n, load solutions/W{n}_{k}/solution_001.json, take its
full 'matrix' field (ignoring the recipe), and verify that the matrix is n x n,
has entries in {-1,0,1}, and satisfies M M^T = k I in exact integer arithmetic."""
import json, os, sys
root = sys.argv[1]
ok = bad = 0
for n in range(4, 109, 4):
    for k in range(1, n + 1):
        p = os.path.join(root, "solutions", f"W{n}_{k}", "solution_001.json")
        try:
            d = json.load(open(p))
            M = d["matrix"]
            assert d["n"] == n and d["k"] == k
            assert len(M) == n and all(len(r) == n for r in M)
            assert all(type(x) is int and x in (-1, 0, 1) for r in M for x in r)
            for i in range(n):
                ri = M[i]
                for j in range(i, n):
                    rj = M[j]
                    s = sum(a * b for a, b in zip(ri, rj))
                    if s != (k if i == j else 0):
                        raise AssertionError(f"row {i},{j}: {s}")
            ok += 1
        except Exception as e:
            bad += 1
            print("FAIL", n, k, e)
print(f"checked {ok + bad} pairs: {ok} pass, {bad} fail")
