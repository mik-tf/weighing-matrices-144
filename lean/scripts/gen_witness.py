"""Generate GSW/W<n>_<k>.lean from a GS witness file ("m k" then 4 rows)."""
import sys

src, out = sys.argv[1], sys.argv[2]
sub = sys.argv[3] if len(sys.argv) > 3 else "gs6b"
rows = [l.split() for l in open(src) if l.strip()]
m, k = int(rows[0][0]), int(rows[0][1])
seqs = [[int(x) for x in r] for r in rows[1:5]]
assert all(len(s) == m for s in seqs)
n = 4 * m
name = f"W{n}_{k}"
L = []
L.append("import GSW.Basic\n")
L.append(f"/-! Explicit weighing matrix W({n},{k}) from four GS sequences of length {m}.")
L.append(f"Data: witnesses/{sub}/GS{m}_{k}.txt -/\n")
L.append("namespace GSW\n")
L.append(f"namespace {name}\n")
for nm, s in zip("ABCD", seqs):
    L.append(f"def {nm}l : List ℤ := [{', '.join(str(x) for x in s)}]")
for nm in "ABCD":
    L.append(f"def {nm} : ZMod {m} → ℤ := fun t => {nm}l.getD t.val 0")
L.append("")
L.append(f"theorem weight : paf A 0 + paf B 0 + paf C 0 + paf D 0 = {k} := by decide\n")
L.append(f"theorem pafs : ∀ s : ZMod {m}, s ≠ 0 → paf A s + paf B s + paf C s + paf D s = 0 := by")
L.append("  decide\n")
L.append(f"/-- The {n} x {n} matrix `W` with `W Wᵀ = {k} I`. -/")
L.append(f"theorem gram : gs A B C D * (gs A B C D).transpose = ({k} : ℤ) • (1 : Matrix _ _ ℤ) :=")
L.append(f"  gs_gram A B C D {k} weight pafs\n")
L.append(f"end {name}\n")
L.append("end GSW")
open(out, "w").write("\n".join(L) + "\n")
print(out)
