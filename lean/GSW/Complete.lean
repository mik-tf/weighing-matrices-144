import GSW.W116_All
import GSW.W124_All
import GSW.W132_All
import GSW.W136_All
import GSW.W140_All
import GSW.W136_135
import GSW.W140_139

/-!
# Every weight is realized at orders 116, 124, 132, 136, 140

For each of these orders `n` and every `k ≤ n` there is a ternary
`n × n` integer matrix `W` with `W * Wᵀ = k • 1`.

* `k ≠ n - 1` at `n = 136, 140`, and every `k` at `n = 116, 124, 132`: a
  Goethals-Seidel array (`weighing_<n>_all_gs`).
* `W(136, 135)`: skew doubling of the Paley conference matrix of order `68`
  (`W136_135.weighing`).
* `W(140, 139)`: the Paley conference matrix of order `140` (`W140_139.weighing`).
-/

namespace GSW

/-- The conclusion "a weighing matrix `W(n, k)` exists". -/
def HasWeighing (n k : ℕ) : Prop :=
  ∃ W : Matrix (Fin n) (Fin n) ℤ,
    (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧
    W * W.transpose = (k : ℤ) • (1 : Matrix _ _ ℤ)

theorem weighing_116_complete : ∀ k ≤ 116, HasWeighing 116 k :=
  fun k hk => (weighing_116_all_gs k hk).1

theorem weighing_124_complete : ∀ k ≤ 124, HasWeighing 124 k :=
  fun k hk => (weighing_124_all_gs k hk).1

theorem weighing_132_complete : ∀ k ≤ 132, HasWeighing 132 k :=
  fun k hk => (weighing_132_all_gs k hk).1

theorem weighing_136_complete : ∀ k ≤ 136, HasWeighing 136 k := by
  intro k hk
  by_cases h : k = 135
  · subst h; exact W136_135.weighing
  · exact (weighing_136_all_gs k hk h).1

theorem weighing_140_complete : ∀ k ≤ 140, HasWeighing 140 k := by
  intro k hk
  by_cases h : k = 139
  · subst h; exact W140_139.weighing
  · exact (weighing_140_all_gs k hk h).1

/-- All five orders at once, with the conclusion written out in full. -/
theorem weighing_five_orders_complete :
    ∀ n ∈ ({116, 124, 132, 136, 140} : Finset ℕ), ∀ k ≤ n,
      ∃ W : Matrix (Fin n) (Fin n) ℤ,
        (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧
        W * W.transpose = (k : ℤ) • (1 : Matrix _ _ ℤ) := by
  intro n hn k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact weighing_116_complete k hk
  · exact weighing_124_complete k hk
  · exact weighing_132_complete k hk
  · exact weighing_136_complete k hk
  · exact weighing_140_complete k hk

end GSW
