import GSW.Paley

/-! # W(136, 135) by skew doubling of the Paley matrix for `q = 67`

`chi` is the quadratic character of `ZMod 67` (Euler's criterion, `t ^ 33`). Its
bordered circulant `S` is skew of order `68` with `S * Sᵀ = 67 • 1`. The doubling
`[[S, 1 + S], [S - 1, -S]]` is ternary of order `136` with Gram matrix
`(2 * 67 + 1) • 1 = 135 • 1`; adding the identity gives the classical skew Hadamard
matrix of order `136 = 2 * 68`. -/

set_option maxRecDepth 200000

namespace GSW
namespace W136_135

/-- Quadratic character of `ZMod 67` via Euler's criterion. -/
def chi : ZMod 67 → ℤ := fun t =>
  if t.val = 0 then 0 else if t.val ^ 33 % 67 = 1 then 1 else -1

theorem tern : Tern chi := by unfold Tern; decide
theorem sum_zero : ∑ t, chi t = 0 := by decide
theorem paf_zero : paf chi 0 = ((67 : ℕ) : ℤ) - 1 := by decide
theorem paf_ne : ∀ s : ZMod 67, s ≠ 0 → paf chi s = -1 := by decide
theorem zero : chi 0 = 0 := by decide
theorem odd : ∀ t, chi (-t) = -chi t := by decide

theorem gram68 : paleyMat chi * (paleyMat chi).transpose = ((67 : ℕ) : ℤ) • (1 : Matrix _ _ ℤ) :=
  paley_gram chi sum_zero paf_zero paf_ne

theorem skew68 : (paleyMat chi).transpose = -paleyMat chi := paley_skew chi odd

theorem gram : skewDouble (paleyMat chi) * (skewDouble (paleyMat chi)).transpose =
    (2 * ((67 : ℕ) : ℤ) + 1) • (1 : Matrix _ _ ℤ) :=
  skewDouble_gram _ _ skew68 gram68

/-- `W(136, 135)` exists. -/
theorem weighing :
    ∃ W : Matrix (Fin 136) (Fin 136) ℤ,
      (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧
      W * W.transpose = ((135 : ℕ) : ℤ) • (1 : Matrix _ _ ℤ) := by
  have h := fin_of_gram (n := 136) (by simp [ZMod.card]) (skewDouble (paleyMat chi)) _
    (skewDouble_tern _ (paley_tern chi tern) (paley_diag chi zero)) gram
  norm_num at h ⊢
  exact h

end W136_135
end GSW
