"""Novelty audit for W(n,k), n in {116, 124, 132, 136, 140}, every 0 <= k <= n.

For each (n, k) we list every classical route that could give W(n,k), using a
deliberately GENEROUS catalogue of smaller weighing matrices, so that the set of
weights reported as 'no classical route' is as small (conservative) as possible:

  * n' = 0 mod 4 and n' <= 108: every k' (arXiv:2610.33976)
  * n' in {112, 120, 128}: every k' (Koukouvinos-Seberry, AJC 8 (1993), Theorem 3, Corollary 8)
  * n' = 2 mod 4: every k' that is a sum of two squares (necessary condition only)
  * n' odd: every square k' with (n'-k')^2 - (n'-k') + 1 >= n' (necessary only)

Routes checked:
  D  direct sum W(a,k) + W(n-a,k), any split (both parts from the catalogue)
  K  Kronecker product W(a,k1) x W(b,k2), any factorisation n = a b, k = k1 k2
     (this includes doubling H_2 x W(n/2, k/2) = W(2,2) x W(n/2, k/2))
  O  OD(4m; m, m, m, m) from T-sequences of length m (Baumert-Hall array),
     giving k = m, 2m, 3m, 4m. Only odd m is used: base sequences BS(j+1, j)
     give T-sequences of length 2j+1 (Turyn 1974), and BS(j+1, j) exist for
     j <= 38 (Djokovic, arXiv:1003.1454), so m = 29, 31, 33, 35 are covered.
     Even m (here m = 34) is not used; no pair at n = 136 needs it.
  C  Goethals-Seidel array with four circulant weighing matrices CW(m, a_i)
     (zero allowed) in the slots, giving k = a_1 + a_2 + a_3 + a_4. Generous:
     every square a <= m is allowed, subject for odd m to the odd-order
     condition (m-a)^2 - (m-a) + 1 >= m. This includes the projective-plane
     CW(31, 25) and CW(m, 1) = identity, and every known CW table entry.
  S  skew-Hadamard (k = n-1) and Paley I when n-1 is a prime power = 3 mod 4
  H  Hadamard (k = n)
  Z  k = 0 (zero matrix)

Our explicit constructions: Goethals-Seidel witness files witnesses/*/GS<m>_<k>.txt,
plus the Lean Paley constructions for W(140,139) and W(136,135).

Run: python3 novelty_audit.py  (prints the markdown tables used in
novelty-audit-116-140.md)
"""
import itertools, math, os, re

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
ORDERS = (116, 124, 132, 136, 140)
COMPLETE_0MOD4 = {n for n in range(4, 109, 4)} | {112, 120, 128}
TSEQ_MISSING = {79, 97}


def is_pp(q):
    if q < 2:
        return False
    for p in range(2, q + 1):
        if q % p == 0:
            while q % p == 0:
                q //= p
            return q == 1
    return False


def sum2sq(k):
    return any(math.isqrt(k - a * a) ** 2 == k - a * a for a in range(math.isqrt(k) + 1))


def cat(n, k):
    """Generous catalogue of W(n,k) with n < target."""
    if k == 0 or k > n:
        return False
    if n == 1:
        return k == 1
    if n % 4 == 0:
        return n in COMPLETE_0MOD4
    if n % 2 == 0:
        return sum2sq(k)
    r = math.isqrt(k)
    return r * r == k and (n - k) ** 2 - (n - k) + 1 >= n


def cw_weights(m):
    """Generous set of weights a with a circulant CW(m, a) (0 = zero matrix)."""
    out = [0]
    for r in range(1, math.isqrt(m) + 1):
        a = r * r
        if m % 2 == 0 or (m - a) ** 2 - (m - a) + 1 >= m:
            out.append(a)
    return out


def cw_route(n, k):
    m = n // 4
    w = cw_weights(m)
    for c in itertools.combinations_with_replacement(w, 4):
        if sum(c) == k:
            return c
    return None


def routes(n, k):
    why = []
    if k == 0:
        return ["Z"]
    for a in range(1, n // 2 + 1):
        if cat(a, k) and cat(n - a, k):
            why.append(f"D: W({a},{k})+W({n - a},{k})")
            break
    for a in range(2, n // 2 + 1):
        if n % a:
            continue
        b = n // a
        for k1 in range(1, a + 1):
            if k % k1 == 0 and k // k1 <= b and cat(a, k1) and cat(b, k // k1):
                why.append(f"K: W({a},{k1})xW({b},{k // k1})")
    m = n // 4
    if m % 2 == 1 and m not in TSEQ_MISSING and k % m == 0 and 1 <= k // m <= 4:
        why.append(f"O: OD({n};{m},{m},{m},{m})")
    c = cw_route(n, k)
    if c:
        why.append("C: GS(" + ",".join(f"CW({m},{a})" for a in c) + ")")
    if k == n - 1:
        why.append("S: skew-Hadamard" + (" (Paley I)" if is_pp(n - 1) and (n - 1) % 4 == 3 else ""))
    if k == n:
        why.append("H: Hadamard")
    return why


def witnesses(m):
    ks = set()
    for sub in os.listdir(os.path.join(ROOT, "witnesses")):
        d = os.path.join(ROOT, "witnesses", sub)
        if not os.path.isdir(d):
            continue
        for f in os.listdir(d):
            mm = re.match(rf"GS{m}_(\d+)\.txt$", f)
            if mm:
                ks.add(int(mm.group(1)))
    return ks


if __name__ == "__main__":
    summary = []
    for n in ORDERS:
        m = n // 4
        gs = witnesses(m)
        paley = {140: 139, 136: 135}.get(n)
        newk, cov = [], 0
        print(f"\n### n = {n} (m = {m})\n")
        print("| k | classical route(s) | explicit construction here |\n|---|---|---|")
        for k in range(n + 1):
            r = routes(n, k)
            ours = "GS" if k in gs else ("Paley (Lean)" if k == paley else "-")
            if r:
                cov += 1
            else:
                newk.append(k)
            print(f"| {k} | {'; '.join(r[:2]) if r else 'none found'} | {ours} |")
        missing_ours = [k for k in newk if k not in gs and k != paley]
        summary.append((n, n + 1, cov, newk, missing_ours))
    print("\n## Summary\n")
    print("| n | weights | classical route | no classical route | without our construction |")
    print("|---|---|---|---|---|")
    tot = 0
    for n, w, c, nk, mo in summary:
        tot += len(nk)
        print(f"| {n} | {w} | {c} | {len(nk)} | {len(mo)} |")
        print(f"<!-- n={n} no-route: {nk} -->")
    print(f"\nTotal weights with no classical route found: {tot}")
