import GSW.Basic

/-! Explicit weighing matrix W(112,71) from four GS sequences of length 28.
Data: witnesses/gs6b/GS28_71.txt -/

namespace GSW

namespace W112_71

def Al : List ℤ := [0, -1, 1, 0, 0, 1, 0, 1, -1, 0, -1, 0, 1, 1, -1, 0, 0, 0, 0, 0, -1, 1, 0, 1, 1, 0, -1, 1]
def Bl : List ℤ := [1, 1, -1, -1, 0, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, 1, 1, -1, 1]
def Cl : List ℤ := [-1, -1, 0, 1, -1, 1, 0, 1, 0, 1, 1, -1, 1, 0, 0, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1]
def Dl : List ℤ := [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 1]
def A : ZMod 28 → ℤ := fun t => Al.getD t.val 0
def B : ZMod 28 → ℤ := fun t => Bl.getD t.val 0
def C : ZMod 28 → ℤ := fun t => Cl.getD t.val 0
def D : ZMod 28 → ℤ := fun t => Dl.getD t.val 0

theorem weight : paf A 0 + paf B 0 + paf C 0 + paf D 0 = 71 := by decide

theorem pafs : ∀ s : ZMod 28, s ≠ 0 → paf A s + paf B s + paf C s + paf D s = 0 := by
  decide

/-- The 112 x 112 matrix `W` with `W Wᵀ = 71 I`. -/
theorem gram : gs A B C D * (gs A B C D).transpose = (71 : ℤ) • (1 : Matrix _ _ ℤ) :=
  gs_gram A B C D 71 weight pafs

end W112_71

end GSW
