import GSW.Basic

/-! Explicit weighing matrix W(132,131) from four GS sequences of length 33.
Data: witnesses/gs6e/GS33_131.txt -/

namespace GSW

namespace W132_131

def Al : List ℤ := [1, -1, -1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, -1]
def Bl : List ℤ := [-1, -1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, -1]
def Cl : List ℤ := [-1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 1, 1, 0, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, -1]
def Dl : List ℤ := [-1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, -1, -1, -1, 1]
def A : ZMod 33 → ℤ := fun t => Al.getD t.val 0
def B : ZMod 33 → ℤ := fun t => Bl.getD t.val 0
def C : ZMod 33 → ℤ := fun t => Cl.getD t.val 0
def D : ZMod 33 → ℤ := fun t => Dl.getD t.val 0

theorem weight : paf A 0 + paf B 0 + paf C 0 + paf D 0 = 131 := by decide

theorem pafs : ∀ s : ZMod 33, s ≠ 0 → paf A s + paf B s + paf C s + paf D s = 0 := by
  decide

/-- The 132 x 132 matrix `W` with `W Wᵀ = 131 I`. -/
theorem gram : gs A B C D * (gs A B C D).transpose = (131 : ℤ) • (1 : Matrix _ _ ℤ) :=
  gs_gram A B C D 131 weight pafs

end W132_131

end GSW
