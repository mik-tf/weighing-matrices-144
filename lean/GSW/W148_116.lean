import GSW.Basic

/-! Explicit weighing matrix W(148,116) from four GS sequences of length 37.
Data: witnesses/gs6e/GS37_116.txt -/

namespace GSW

namespace W148_116

def Al : List ℤ := [1, 1, 1, -1, 0, 0, -1, 1, 1, -1, -1, 0, -1, 0, 1, 0, -1, 0, -1, 1, 1, 1, -1, 0, 0, -1, -1, 1, -1, 0, 0, 1, -1, 1, 1, 1, 1]
def Bl : List ℤ := [-1, -1, 0, 0, -1, 0, 0, 0, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, -1, -1, 0, 0, 1, 0, 0, 0, 0, 1]
def Cl : List ℤ := [-1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, -1, -1, -1, 1]
def Dl : List ℤ := [-1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 1, -1, 1, -1, 1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1]
def A : ZMod 37 → ℤ := fun t => Al.getD t.val 0
def B : ZMod 37 → ℤ := fun t => Bl.getD t.val 0
def C : ZMod 37 → ℤ := fun t => Cl.getD t.val 0
def D : ZMod 37 → ℤ := fun t => Dl.getD t.val 0

theorem weight : paf A 0 + paf B 0 + paf C 0 + paf D 0 = 116 := by decide

theorem pafs : ∀ s : ZMod 37, s ≠ 0 → paf A s + paf B s + paf C s + paf D s = 0 := by
  decide

/-- The 148 x 148 matrix `W` with `W Wᵀ = 116 I`. -/
theorem gram : gs A B C D * (gs A B C D).transpose = (116 : ℤ) • (1 : Matrix _ _ ℤ) :=
  gs_gram A B C D 116 weight pafs

end W148_116

end GSW
