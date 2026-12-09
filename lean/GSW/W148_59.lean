import GSW.Basic

/-! Explicit weighing matrix W(148,59) from four GS sequences of length 37.
Data: witnesses/gs6e/GS37_59.txt -/

namespace GSW

namespace W148_59

def Al : List ℤ := [0, -1, 1, -1, 1, 0, -1, 0, 1, -1, 0, 1, 1, 0, -1, -1, -1, -1, -1, -1, 0, -1, 1, 1, -1, 0, -1, 0, 1, 1, -1, 0, 1, 0, 1, 0, 0]
def Bl : List ℤ := [0, 0, 0, 0, 0, -1, 1, -1, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0]
def Cl : List ℤ := [0, 0, -1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def Dl : List ℤ := [0, 0, 0, 0, 1, 0, 0, -1, -1, -1, 0, 1, 0, 0, -1, 1, -1, -1, 1, 1, -1, 0, 0, 1, 1, 0, 0, -1, 0, 0, -1, -1, -1, 1, -1, 0, 0]
def A : ZMod 37 → ℤ := fun t => Al.getD t.val 0
def B : ZMod 37 → ℤ := fun t => Bl.getD t.val 0
def C : ZMod 37 → ℤ := fun t => Cl.getD t.val 0
def D : ZMod 37 → ℤ := fun t => Dl.getD t.val 0

theorem weight : paf A 0 + paf B 0 + paf C 0 + paf D 0 = 59 := by decide

theorem pafs : ∀ s : ZMod 37, s ≠ 0 → paf A s + paf B s + paf C s + paf D s = 0 := by
  decide

/-- The 148 x 148 matrix `W` with `W Wᵀ = 59 I`. -/
theorem gram : gs A B C D * (gs A B C D).transpose = (59 : ℤ) • (1 : Matrix _ _ ℤ) :=
  gs_gram A B C D 59 weight pafs

end W148_59

end GSW
