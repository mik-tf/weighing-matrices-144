"""Generate GSW/W<n>_All.lean: one theorem covering every weight 0..n of order n = 4m.

Usage: gen_all.py M OUT [SKIP]
SKIP: optional comma list of weights with no GS witness (for even m, k = 4m-1 has
none by Macias-Quintero Prop. 14); the theorem then assumes k differs from each.
Needs GSW/W<n>_<k>.lean for every other k = 0..n (module GSW.W<n>_<k>, defs A B C D,
theorems weight and pafs)."""
import sys

m, out = int(sys.argv[1]), sys.argv[2]
n = 4 * m
skip = [int(x) for x in sys.argv[3].split(",")] if len(sys.argv) > 3 and sys.argv[3] else []
ks = [k for k in range(n + 1) if k not in skip]
L = ["import GSW.Realize"]
L += [f"import GSW.W{n}_{k}" for k in ks]
L.append("")
note = "" if not skip else " except " + ", ".join(map(str, skip)) + " (no GS witness found there; W(n, n-1) is cited from a skew-Hadamard matrix of order n)"
L.append(f"/-! Every weight `k = 0..{n}`{note}: an explicit Goethals-Seidel witness for W({n}, k). -/")
L.append("")
L.append("namespace GSW")
L.append(f"namespace W{n}_All")
L.append("")
for k in ks:
    ns = f"W{n}_{k}"
    L.append(f"theorem r{k} : GSRealizes {m} {k} {ns}.A {ns}.B {ns}.C {ns}.D :=")
    L.append(f"  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,")
    L.append(f"   by unfold Tern; decide, by simpa using {ns}.weight, {ns}.pafs⟩")
    L.append("")
L.append("end " + f"W{n}_All")
L.append("")
L.append(f"/-- For every `k ≤ {n}` there is a `{{0, 1, -1}}` matrix `W` of order {n} with")
L.append(f"`W * Wᵀ = k • 1`, and it comes from an explicit 4-circulant Goethals-Seidel")
L.append(f"quadruple `A B C D : ZMod {m} → ℤ`. -/")
hyp = "".join(f" (hne{s} : k ≠ {s})" for s in skip)
L.append(f"theorem weighing_{n}_all_gs (k : ℕ) (hk : k ≤ {n}){hyp} :")
L.append(f"    (∃ W : Matrix (Fin {n}) (Fin {n}) ℤ,")
L.append(f"      (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧")
L.append(f"      W * W.transpose = (k : ℤ) • (1 : Matrix _ _ ℤ)) ∧")
L.append(f"    ∃ A B C D : ZMod {m} → ℤ, GSRealizes {m} k A B C D ∧")
L.append(f"      gs A B C D * (gs A B C D).transpose = (k : ℤ) • (1 : Matrix _ _ ℤ) := by")
L.append(f"  suffices h : ∃ A B C D : ZMod {m} → ℤ, GSRealizes {m} k A B C D by")
L.append(f"    obtain ⟨A, B, C, D, hr⟩ := h")
L.append(f"    exact ⟨hr.spec.2, A, B, C, D, hr, hr.spec.1⟩")
L.append(f"  interval_cases k")
for k in range(n + 1):
    if k in skip:
        L.append(f"  · exact (hne{k} rfl).elim")
    else:
        L.append(f"  · exact ⟨_, _, _, _, W{n}_All.r{k}⟩")
L.append("")
L.append("end GSW")
open(out, "w").write("\n".join(L) + "\n")
print(out)
