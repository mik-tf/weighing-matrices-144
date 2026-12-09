import GSW.Basic

/-! Explicit weighing matrix W(140,124) from four GS sequences of length 35.
Data: witnesses/gs6e/GS35_124.txt -/

namespace GSW

namespace W140_124

def Al : List ℤ := [0, -1, -1, 0, 0, 0, 1, 0, 0, -1, -1, -1, 0, -1, -1, 1, 1, 0, 0, 1, -1, 1, -1, 1, -1, 0, 1, 1, -1, 1, 1, -1, 0, -1, 1]
def Bl : List ℤ := [1, 0, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, -1, 1, -1, 0, -1, 1, -1, 1, -1, 1, 0, -1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1]
def Cl : List ℤ := [-1, 1, 1, 1, -1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, 0, -1, -1, 1, -1, -1, -1, -1]
def Dl : List ℤ := [-1, 1, -1, -1, 1, 1, -1, -1, -1, 0, -1, -1, 1, 1, 1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1, 1]
def A : ZMod 35 → ℤ := fun t => Al.getD t.val 0
def B : ZMod 35 → ℤ := fun t => Bl.getD t.val 0
def C : ZMod 35 → ℤ := fun t => Cl.getD t.val 0
def D : ZMod 35 → ℤ := fun t => Dl.getD t.val 0

theorem weight : paf A 0 + paf B 0 + paf C 0 + paf D 0 = 124 := by decide

theorem pafs : ∀ s : ZMod 35, s ≠ 0 → paf A s + paf B s + paf C s + paf D s = 0 := by
  decide

/-- The 140 x 140 matrix `W` with `W Wᵀ = 124 I`. -/
theorem gram : gs A B C D * (gs A B C D).transpose = (124 : ℤ) • (1 : Matrix _ _ ℤ) :=
  gs_gram A B C D 124 weight pafs

end W140_124

end GSW
