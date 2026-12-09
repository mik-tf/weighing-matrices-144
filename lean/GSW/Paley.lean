import GSW.Realize

/-!
# Paley conference matrices and skew doubling

Two classical constructions, proved here in general and then instantiated.

* `paleyMat X`: the bordered circulant of a sequence `X : ZMod q → ℤ`,
  ```
  [ 0   1 ... 1 ]
  [ -1          ]
  [ :  X (j - i) ]
  [ -1          ]
  ```
  If `X` sums to `0`, `paf X 0 = q - 1` and `paf X s = -1` for `s ≠ 0`, then
  `P * Pᵀ = q • 1` (`paley_gram`). For `X` the Legendre symbol modulo a prime
  `q = 3 mod 4` this is the Paley type I skew conference matrix of order `q + 1`.

* `skewDouble S = [[S, S + 1], [S - 1, -S]]`: if `Sᵀ = -S` and `S * Sᵀ = c • 1`
  then `D * Dᵀ = (2 c + 1) • 1` (`skewDouble_gram`). With `S` a skew conference
  matrix of order `n` this gives one of order `2 n`.
-/

open Finset

namespace GSW

section Paley

variable {q : ℕ} [NeZero q]
set_option linter.unusedSectionVars false

/-- The bordered circulant (Paley core) of `X`. -/
def paleyMat (X : ZMod q → ℤ) : Matrix (Option (ZMod q)) (Option (ZMod q)) ℤ :=
  fun a b =>
    match a, b with
    | none, none => 0
    | none, some _ => 1
    | some _, none => -1
    | some i, some j => X (j - i)

lemma sum_shift (X : ZMod q → ℤ) (c : ZMod q) : ∑ t, X (t + c) = ∑ t, X t :=
  Fintype.sum_equiv (Equiv.addRight c) _ _ (fun _ => rfl)

theorem paley_gram (X : ZMod q → ℤ) (hsum : ∑ t, X t = 0)
    (h0 : paf X 0 = (q : ℤ) - 1) (hs : ∀ s : ZMod q, s ≠ 0 → paf X s = -1) :
    paleyMat X * (paleyMat X).transpose = (q : ℤ) • (1 : Matrix _ _ ℤ) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rcases a with _ | i <;> rcases b with _ | j
  · simp [paleyMat, ZMod.card]
  · simp only [paleyMat, one_mul, zero_mul, zero_add, reduceCtorEq, ite_false, mul_zero]
    simpa [sub_eq_add_neg, sum_shift] using hsum
  · simp only [paleyMat, mul_one, mul_zero, zero_add, reduceCtorEq, ite_false]
    simpa [sub_eq_add_neg, sum_shift] using hsum
  · simp only [paleyMat, neg_mul_neg, one_mul, Option.some.injEq]
    have hcc : ∑ t, X (t - i) * X (t - j) = cc X X (i - j) := by
      simpa [sub_eq_add_neg, add_comm] using sum_pp X X (-i) (-j)
    rw [hcc]
    split_ifs with h
    · subst h; simp only [sub_self]; unfold paf at h0; rw [h0]; ring
    · have := hs (i - j) (sub_ne_zero.mpr h); unfold paf at this; rw [this]; ring

/-- Entries of the Paley core are ternary when `X` is. -/
theorem paley_tern (X : ZMod q → ℤ) (hX : Tern X) (a b : Option (ZMod q)) :
    paleyMat X a b = 0 ∨ paleyMat X a b = 1 ∨ paleyMat X a b = -1 := by
  rcases a with _ | i <;> rcases b with _ | j
  · simp [paleyMat]
  · simp [paleyMat]
  · simp [paleyMat]
  · exact hX (j - i)

/-- The Paley core has zero diagonal when `X 0 = 0`. -/
theorem paley_diag (X : ZMod q → ℤ) (hX0 : X 0 = 0) (a : Option (ZMod q)) :
    paleyMat X a a = 0 := by
  rcases a with _ | i <;> simp [paleyMat, hX0]

/-- The Paley core is skew when `X` is odd. -/
theorem paley_skew (X : ZMod q → ℤ) (hodd : ∀ s, X (-s) = -X s) :
    (paleyMat X).transpose = -paleyMat X := by
  ext a b
  rcases a with _ | i <;> rcases b with _ | j <;>
    simp [paleyMat, Matrix.transpose_apply]
  rw [← neg_sub, hodd]

end Paley

section Double

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Skew doubling `[[S, S + 1], [S - 1, -S]]`. -/
def skewDouble (S : Matrix ι ι ℤ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ :=
  Matrix.fromBlocks S (S + 1) (S - 1) (-S)

theorem skewDouble_gram (S : Matrix ι ι ℤ) (c : ℤ) (hskew : S.transpose = -S)
    (hS : S * S.transpose = c • (1 : Matrix ι ι ℤ)) :
    skewDouble S * (skewDouble S).transpose = (2 * c + 1) • (1 : Matrix _ _ ℤ) := by
  have hSS : S * S = -(c • (1 : Matrix ι ι ℤ)) := by
    rw [hskew, Matrix.mul_neg] at hS; rw [← hS, neg_neg]
  unfold skewDouble
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_smul]
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_neg,
    Matrix.transpose_one, hskew, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_one, Matrix.one_mul,
    hSS, smul_zero]
  congr 1 <;> module

/-- Entries of the double are ternary when `S` is ternary with zero diagonal. -/
theorem skewDouble_tern (S : Matrix ι ι ℤ)
    (hS : ∀ i j, S i j = 0 ∨ S i j = 1 ∨ S i j = -1) (hd : ∀ i, S i i = 0)
    (x y : ι ⊕ ι) :
    skewDouble S x y = 0 ∨ skewDouble S x y = 1 ∨ skewDouble S x y = -1 := by
  have hp : ∀ i j, (S + 1) i j = 0 ∨ (S + 1) i j = 1 ∨ (S + 1) i j = -1 := by
    intro i j
    by_cases h : i = j
    · subst h; simp [Matrix.add_apply, hd]
    · simp only [Matrix.add_apply, Matrix.one_apply, h, ite_false, add_zero]; exact hS i j
  have hm : ∀ i j, (S - 1) i j = 0 ∨ (S - 1) i j = 1 ∨ (S - 1) i j = -1 := by
    intro i j
    by_cases h : i = j
    · subst h; simp [Matrix.sub_apply, hd]
    · simp only [Matrix.sub_apply, Matrix.one_apply, h, ite_false, sub_zero]; exact hS i j
  rcases x with i | i <;> rcases y with j | j <;>
    simp only [skewDouble, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply]
  · exact hS i j
  · exact hp i j
  · exact hm i j
  · exact tern_neg (hS i j)

end Double

/-- Package: a ternary matrix on any index type of card `n` with `M Mᵀ = c • 1`
gives one on `Fin n`. -/
theorem fin_of_gram {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (hc : Fintype.card ι = n) (M : Matrix ι ι ℤ) (c : ℤ)
    (ht : ∀ i j, M i j = 0 ∨ M i j = 1 ∨ M i j = -1)
    (hg : M * M.transpose = c • (1 : Matrix ι ι ℤ)) :
    ∃ W : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧
      W * W.transpose = c • (1 : Matrix _ _ ℤ) := by
  let e : ι ≃ Fin n := Fintype.equivFinOfCardEq hc
  refine ⟨Matrix.reindex e e M, ?_, reindex_gram e _ _ hg⟩
  intro i j
  simpa [Matrix.reindex_apply] using ht (e.symm i) (e.symm j)

end GSW
