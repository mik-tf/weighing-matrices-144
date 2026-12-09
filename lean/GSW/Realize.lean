import GSW.Basic

/-! Generic packaging of a Goethals-Seidel witness.

`GSRealizes m k A B C D` says that the four length `m` sequences have entries in
`{0, 1, -1}`, total weight `k` and summed periodic autocorrelation zero at every
nonzero shift. From it we get the GS Gram identity and a `{0, 1, -1}` matrix
`W : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ` with `W * Wᵀ = k • 1`. -/

namespace GSW

variable {m : ℕ} [NeZero m]

/-- All values of `X` lie in `{0, 1, -1}`. -/
def Tern (X : ZMod m → ℤ) : Prop := ∀ t, X t = 0 ∨ X t = 1 ∨ X t = -1

/-- A Goethals-Seidel witness for `W(4m, k)`. -/
def GSRealizes (m : ℕ) [NeZero m] (k : ℕ) (A B C D : ZMod m → ℤ) : Prop :=
  Tern A ∧ Tern B ∧ Tern C ∧ Tern D ∧
  paf A 0 + paf B 0 + paf C 0 + paf D 0 = (k : ℤ) ∧
  ∀ s : ZMod m, s ≠ 0 → paf A s + paf B s + paf C s + paf D s = 0

lemma tern_neg {x : ℤ} (h : x = 0 ∨ x = 1 ∨ x = -1) : -x = 0 ∨ -x = 1 ∨ -x = -1 := by
  omega

omit [NeZero m] in
/-- Every entry of the GS array of four ternary sequences is ternary. -/
theorem gs_tern {A B C D : ZMod m → ℤ} (hA : Tern A) (hB : Tern B) (hC : Tern C)
    (hD : Tern D) (x y : Fin 4 × ZMod m) :
    gs A B C D x y = 0 ∨ gs A B C D x y = 1 ∨ gs A B C D x y = -1 := by
  obtain ⟨a, i⟩ := x
  obtain ⟨b, t⟩ := y
  fin_cases a <;> fin_cases b <;>
    simp only [gs, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.empty_val',
      Matrix.cons_val_fin_one] <;>
    first
    | exact hA _ | exact hB _ | exact hC _ | exact hD _
    | exact tern_neg (hA _) | exact tern_neg (hB _) | exact tern_neg (hC _)
    | exact tern_neg (hD _)

lemma card_idx : Fintype.card (Fin 4 × ZMod m) = 4 * m := by
  simp [ZMod.card]

/-- Reindexing a matrix along an equivalence preserves `W * Wᵀ = c • 1`. -/
lemma reindex_gram {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℤ) (c : ℤ) (h : M * M.transpose = c • (1 : Matrix ι ι ℤ)) :
    Matrix.reindex e e M * (Matrix.reindex e e M).transpose = c • (1 : Matrix κ κ ℤ) := by
  rw [Matrix.transpose_reindex]
  simp only [Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv, h]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
    e.symm.injective.eq_iff, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- A GS witness gives the Gram identity for the GS array and an explicit
`{0, 1, -1}` matrix of order `4m` with `W * Wᵀ = k • 1`. -/
theorem GSRealizes.spec {k : ℕ} {A B C D : ZMod m → ℤ} (h : GSRealizes m k A B C D) :
    gs A B C D * (gs A B C D).transpose = (k : ℤ) • (1 : Matrix _ _ ℤ) ∧
    ∃ W : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ,
      (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧
      W * W.transpose = (k : ℤ) • (1 : Matrix _ _ ℤ) := by
  obtain ⟨hA, hB, hC, hD, h0, hs⟩ := h
  have hg := gs_gram A B C D (k : ℤ) h0 hs
  refine ⟨hg, ?_⟩
  let e : Fin 4 × ZMod m ≃ Fin (4 * m) := Fintype.equivFinOfCardEq card_idx
  refine ⟨Matrix.reindex e e (gs A B C D), ?_, reindex_gram e _ _ hg⟩
  intro i j
  simpa [Matrix.reindex_apply] using gs_tern hA hB hC hD (e.symm i) (e.symm j)

end GSW
