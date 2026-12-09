import GSW.Basic

/-! Explicit weighing matrix W(112,79) from four GS sequences of length 28.
Data: witnesses/gs6b/GS28_79.txt -/

namespace GSW

namespace W112_79

def Al : List ℤ := [0, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 0, 1, 0, 0, 1]
def Bl : List ℤ := [-1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1, 0, 1]
def Cl : List ℤ := [0, 0, 0, 1, 0, 0, -1, 0, 0, -1, 1, 0, 0, -1, 0, -1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0]
def Dl : List ℤ := [1, -1, -1, 1, 1, 0, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 1, 0, 0, 0, 0, 0, 1, -1, -1, 0]
def A : ZMod 28 → ℤ := fun t => Al.getD t.val 0
def B : ZMod 28 → ℤ := fun t => Bl.getD t.val 0
def C : ZMod 28 → ℤ := fun t => Cl.getD t.val 0
def D : ZMod 28 → ℤ := fun t => Dl.getD t.val 0

theorem weight : paf A 0 + paf B 0 + paf C 0 + paf D 0 = 79 := by decide

theorem pafs : ∀ s : ZMod 28, s ≠ 0 → paf A s + paf B s + paf C s + paf D s = 0 := by
  decide

/-- The 112 x 112 matrix `W` with `W Wᵀ = 79 I`. -/
theorem gram : gs A B C D * (gs A B C D).transpose = (79 : ℤ) • (1 : Matrix _ _ ℤ) :=
  gs_gram A B C D 79 weight pafs

end W112_79

end GSW
