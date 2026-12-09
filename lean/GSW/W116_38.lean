import GSW.Basic

/-! Explicit weighing matrix W(116,38) from four GS sequences of length 29.
Data: witnesses/gs6e/GS29_38.txt -/

namespace GSW

namespace W116_38

def Al : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 1]
def Bl : List ℤ := [0, 0, 1, -1, -1, 0, 0, 0, 0, -1, 0, 0, 0, -1, -1, 1, 1, -1, 1, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0]
def Cl : List ℤ := [-1, 1, -1, 0, -1, 0, -1, 0, 0, 0, 0, -1, 0, 1, -1, 0, 1, 0, 0, 0, -1, -1, -1, 0, -1, 1, 0, 1, 0]
def Dl : List ℤ := [1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
def A : ZMod 29 → ℤ := fun t => Al.getD t.val 0
def B : ZMod 29 → ℤ := fun t => Bl.getD t.val 0
def C : ZMod 29 → ℤ := fun t => Cl.getD t.val 0
def D : ZMod 29 → ℤ := fun t => Dl.getD t.val 0

theorem weight : paf A 0 + paf B 0 + paf C 0 + paf D 0 = 38 := by decide

theorem pafs : ∀ s : ZMod 29, s ≠ 0 → paf A s + paf B s + paf C s + paf D s = 0 := by
  decide

/-- The 116 x 116 matrix `W` with `W Wᵀ = 38 I`. -/
theorem gram : gs A B C D * (gs A B C D).transpose = (38 : ℤ) • (1 : Matrix _ _ ℤ) :=
  gs_gram A B C D 38 weight pafs

end W116_38

end GSW
