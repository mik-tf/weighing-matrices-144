import GSW.Paley

/-! # W(140, 139) from the Paley type I construction, `q = 139`

`chi` is the quadratic character of `ZMod 139`, written through Euler's criterion
(`t ^ 69 = 1` exactly when `t` is a nonzero square). Its bordered circulant is a
skew `140 x 140` matrix `S` with `S * Sᵀ = 139 • 1`, so `S` is a `W(140, 139)` and
`1 + S` is a skew Hadamard matrix. All checks below are kernel `decide` on
statements of size `139`. -/

set_option maxRecDepth 200000

namespace GSW
namespace W140_139

/-- Quadratic character of `ZMod 139` via Euler's criterion. -/
def chi : ZMod 139 → ℤ := fun t =>
  if t.val = 0 then 0 else if t.val ^ 69 % 139 = 1 then 1 else -1

theorem tern : Tern chi := by unfold Tern; decide
theorem sum_zero : ∑ t, chi t = 0 := by decide
theorem paf_zero : paf chi 0 = ((139 : ℕ) : ℤ) - 1 := by decide
theorem paf_ne : ∀ s : ZMod 139, s ≠ 0 → paf chi s = -1 := by decide
theorem zero : chi 0 = 0 := by decide
theorem odd : ∀ t, chi (-t) = -chi t := by decide

theorem gram : paleyMat chi * (paleyMat chi).transpose = ((139 : ℕ) : ℤ) • (1 : Matrix _ _ ℤ) :=
  paley_gram chi sum_zero paf_zero paf_ne

theorem skew : (paleyMat chi).transpose = -paleyMat chi := paley_skew chi odd

/-- `W(140, 139)` exists. -/
theorem weighing :
    ∃ W : Matrix (Fin 140) (Fin 140) ℤ,
      (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧
      W * W.transpose = ((139 : ℕ) : ℤ) • (1 : Matrix _ _ ℤ) :=
  fin_of_gram (by simp [ZMod.card]) (paleyMat chi) _ (paley_tern chi tern) gram

end W140_139
end GSW
