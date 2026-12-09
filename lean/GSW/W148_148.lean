import GSW.Basic

/-! Explicit weighing matrix W(148,148) from four GS sequences of length 37.
Data: witnesses/gs6e/GS37_148.txt -/

namespace GSW

namespace W148_148

def Al : List ℤ := [1, -1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1]
def Bl : List ℤ := [-1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1]
def Cl : List ℤ := [1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1, -1, 1]
def Dl : List ℤ := [-1, 1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, -1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1, 1, -1, 1, -1]
def A : ZMod 37 → ℤ := fun t => Al.getD t.val 0
def B : ZMod 37 → ℤ := fun t => Bl.getD t.val 0
def C : ZMod 37 → ℤ := fun t => Cl.getD t.val 0
def D : ZMod 37 → ℤ := fun t => Dl.getD t.val 0

theorem weight : paf A 0 + paf B 0 + paf C 0 + paf D 0 = 148 := by decide

theorem pafs : ∀ s : ZMod 37, s ≠ 0 → paf A s + paf B s + paf C s + paf D s = 0 := by
  decide

/-- The 148 x 148 matrix `W` with `W Wᵀ = 148 I`. -/
theorem gram : gs A B C D * (gs A B C D).transpose = (148 : ℤ) • (1 : Matrix _ _ ℤ) :=
  gs_gram A B C D 148 weight pafs

end W148_148

end GSW
