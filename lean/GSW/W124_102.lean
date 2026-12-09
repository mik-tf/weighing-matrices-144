import GSW.Basic

/-! Explicit weighing matrix W(124,102) from four GS sequences of length 31.
Data: witnesses/gs6e/GS31_102.txt -/

namespace GSW

namespace W124_102

def Al : List ℤ := [-1, -1, -1, 1, 1, 1, 1, -1, 1, 0, 1, 0, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1]
def Bl : List ℤ := [0, 1, -1, 0, 0, 0, 0, 0, 0, -1, 0, 1, -1, -1, -1, 0, -1, 0, 0, 1, -1, -1, 0, 0, 0, 1, -1, 0, -1, 0, 0]
def Cl : List ℤ := [1, 1, -1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, 0, -1, -1, -1, -1, -1, 1, 1, 0]
def Dl : List ℤ := [1, -1, -1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1, 0, 1, -1, -1, 1, 1, -1, -1, -1]
def A : ZMod 31 → ℤ := fun t => Al.getD t.val 0
def B : ZMod 31 → ℤ := fun t => Bl.getD t.val 0
def C : ZMod 31 → ℤ := fun t => Cl.getD t.val 0
def D : ZMod 31 → ℤ := fun t => Dl.getD t.val 0

theorem weight : paf A 0 + paf B 0 + paf C 0 + paf D 0 = 102 := by decide

theorem pafs : ∀ s : ZMod 31, s ≠ 0 → paf A s + paf B s + paf C s + paf D s = 0 := by
  decide

/-- The 124 x 124 matrix `W` with `W Wᵀ = 102 I`. -/
theorem gram : gs A B C D * (gs A B C D).transpose = (102 : ℤ) • (1 : Matrix _ _ ℤ) :=
  gs_gram A B C D 102 weight pafs

end W124_102

end GSW
