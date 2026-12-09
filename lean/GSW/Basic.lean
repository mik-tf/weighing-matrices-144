import Mathlib

/-!
# Goethals-Seidel array: the summed-PAF lemma

Four sequences `A B C D : ZMod m → ℤ` give the Goethals-Seidel array

```
[  A    BR    CR    DR  ]
[ -BR   A    DᵀR  -CᵀR  ]
[ -CR  -DᵀR   A    BᵀR  ]
[ -DR   CᵀR  -BᵀR   A   ]
```

where `X` also denotes the circulant `X i j = X (j - i)` and `R` is the back
identity `R i j = [i + j = m - 1]`. Entrywise:

* circulant          `X i t        = X (t - i)        = X ( t + (-i))`
* `X R`              `(X R) i t    = X (-1 - i - t)   = X (-t + (-1 - i))`
* `Xᵀ R`             `(Xᵀ R) i t   = X (i + t + 1)    = X ( t + (i + 1))`

This is exactly the array built by `check_witness.py gs`. The main theorem
`gs_gram` says: if the PAFs of `A, B, C, D` sum to `0` at every nonzero shift
and to `k` at shift `0`, then `W * Wᵀ = k • 1`.
-/

open Finset

namespace GSW

variable {m : ℕ} [NeZero m]
set_option linter.unusedSectionVars false

/-- Periodic cross-correlation. -/
def cc (X Y : ZMod m → ℤ) (s : ZMod m) : ℤ := ∑ t, X t * Y (t + s)

/-- Periodic convolution. -/
def conv (X Y : ZMod m → ℤ) (s : ZMod m) : ℤ := ∑ t, X t * Y (s - t)

/-- Periodic autocorrelation function. -/
def paf (X : ZMod m → ℤ) (s : ZMod m) : ℤ := cc X X s

lemma sum_pp (X Y : ZMod m → ℤ) (c d : ZMod m) :
    ∑ t, X (t + c) * Y (t + d) = cc X Y (d - c) := by
  unfold cc
  refine Fintype.sum_equiv (Equiv.addRight c) _ _ (fun t => ?_)
  simp only [Equiv.coe_addRight]
  congr 2; ring

lemma sum_nn (X Y : ZMod m → ℤ) (c d : ZMod m) :
    ∑ t, X (-t + c) * Y (-t + d) = cc X Y (d - c) := by
  unfold cc
  refine Fintype.sum_equiv (Equiv.subLeft c) _ _ (fun t => ?_)
  simp only [Equiv.subLeft_apply]
  congr 2 <;> ring

lemma sum_pn (X Y : ZMod m → ℤ) (c d : ZMod m) :
    ∑ t, X (t + c) * Y (-t + d) = conv X Y (c + d) := by
  unfold conv
  refine Fintype.sum_equiv (Equiv.addRight c) _ _ (fun t => ?_)
  simp only [Equiv.coe_addRight]
  congr 2; ring

lemma sum_np (X Y : ZMod m → ℤ) (c d : ZMod m) :
    ∑ t, X (-t + c) * Y (t + d) = conv X Y (c + d) := by
  unfold conv
  refine Fintype.sum_equiv (Equiv.subLeft c) _ _ (fun t => ?_)
  simp only [Equiv.subLeft_apply]
  congr 2 <;> ring

lemma conv_comm (X Y : ZMod m → ℤ) (s : ZMod m) : conv X Y s = conv Y X s := by
  unfold conv
  refine Fintype.sum_equiv (Equiv.subLeft s) _ _ (fun t => ?_)
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  ring

lemma cc_swap (X Y : ZMod m → ℤ) (s : ZMod m) : cc X Y s = cc Y X (-s) := by
  unfold cc
  refine Fintype.sum_equiv (Equiv.addRight s) _ _ (fun t => ?_)
  simp only [Equiv.coe_addRight, add_neg_cancel_right]
  ring

lemma paf_neg (X : ZMod m → ℤ) (s : ZMod m) : paf X (-s) = paf X s := by
  unfold paf; rw [cc_swap]; simp

lemma cc_self_congr (X : ZMod m → ℤ) (s t : ZMod m) (h : s = t ∨ s = -t) :
    cc X X s = cc X X t := by
  rcases h with h | h
  · rw [h]
  · rw [h, cc_swap, neg_neg]

/-- The Goethals-Seidel array, rows and columns indexed by `Fin 4 × ZMod m`. -/
def gs (A B C D : ZMod m → ℤ) : Matrix (Fin 4 × ZMod m) (Fin 4 × ZMod m) ℤ :=
  fun x y =>
    let i := x.2
    let t := y.2
    let c : (ZMod m → ℤ) → ℤ := fun X => X (t + -i)
    let r : (ZMod m → ℤ) → ℤ := fun X => X (-t + (-1 - i))
    let u : (ZMod m → ℤ) → ℤ := fun X => X (t + (i + 1))
    (![![c A, r B, r C, r D],
       ![-r B, c A, u D, -u C],
       ![-r C, -u D, c A, u B],
       ![-r D, u C, -u B, c A]] : Fin 4 → Fin 4 → ℤ) x.1 y.1

/-- Sanity check that the entry formulas are the circulant / back-circulant ones. -/
lemma gs_entries (A B C D : ZMod m → ℤ) (i t : ZMod m) :
    gs A B C D (0, i) (0, t) = A (t - i) ∧
    gs A B C D (0, i) (1, t) = B (-1 - i - t) ∧
    gs A B C D (1, i) (2, t) = D (i + t + 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [gs] <;> congr 1 <;> ring

/-- Diagonal-block value: the summed PAF at shift `i - j`. -/
lemma diag_val (A B C D : ZMod m → ℤ) (k : ℤ)
    (h0 : paf A 0 + paf B 0 + paf C 0 + paf D 0 = k)
    (hs : ∀ s : ZMod m, s ≠ 0 → paf A s + paf B s + paf C s + paf D s = 0)
    (i j : ZMod m) :
    paf A (i - j) + paf B (i - j) + paf C (i - j) + paf D (i - j) =
      if i = j then k else 0 := by
  split_ifs with h
  · subst h; simpa using h0
  · exact hs _ (sub_ne_zero.mpr h)

theorem gs_gram (A B C D : ZMod m → ℤ) (k : ℤ)
    (h0 : paf A 0 + paf B 0 + paf C 0 + paf D 0 = k)
    (hs : ∀ s : ZMod m, s ≠ 0 → paf A s + paf B s + paf C s + paf D s = 0) :
    gs A B C D * (gs A B C D).transpose = k • (1 : Matrix _ _ ℤ) := by
  have hd := diag_val A B C D k h0 hs
  ext ⟨p, i⟩ ⟨q, j⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type,
    Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  fin_cases p <;> fin_cases q <;>
    simp only [gs, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, neg_mul, mul_neg, neg_neg,
      Finset.sum_neg_distrib, sum_pp, sum_nn, sum_pn, sum_np, true_and, false_and,
      ite_false, mul_zero, Fin.isValue, Fin.reduceEq] <;>
    simp only [show -j - -i = i - j by ring, show -1 - j - (-1 - i) = i - j by ring,
      show j + 1 - (i + 1) = j - i by ring, show j + 1 - -i = i + j + 1 by ring,
      show -j - (i + 1) = -(i + j + 1) by ring, show -i + (-1 - j) = -1 - i - j by ring,
      show -1 - i + -j = -1 - i - j by ring, show -1 - i + (j + 1) = j - i by ring,
      show i + 1 + (-1 - j) = i - j by ring,
      cc_swap B A, cc_swap C A, cc_swap D A, cc_swap C B, cc_swap D B, cc_swap D C,
      conv_comm B A, conv_comm C A, conv_comm D A, conv_comm C B, conv_comm D B,
      conv_comm D C, neg_neg, neg_sub, mul_ite, mul_one, mul_zero] <;>
    first
    | ring1
    | (rw [cc_self_congr A _ (i - j) (by first | (left; ring1) | (right; ring1)),
         cc_self_congr B _ (i - j) (by first | (left; ring1) | (right; ring1)),
         cc_self_congr C _ (i - j) (by first | (left; ring1) | (right; ring1)),
         cc_self_congr D _ (i - j) (by first | (left; ring1) | (right; ring1)), ← hd i j]
       unfold paf; ring1)

end GSW
