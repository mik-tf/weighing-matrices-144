import GSW.Basic

/-! Explicit weighing matrix W(136,68) from four GS sequences of length 34.
Data: witnesses/gs6e/GS34_68.txt -/

namespace GSW

namespace W136_68

def Al : List ℤ := [1, 0, -1, 1, -1, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, -1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0]
def Bl : List ℤ := [0, -1, -1, 1, -1, 1, 0, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 1, 0, -1, 0]
def Cl : List ℤ := [0, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0]
def Dl : List ℤ := [1, 1, 0, -1, 0, 1, 0, -1, 0, 1, -1, -1, 0, 1, 1, 1, 0, -1, 0, 0, 0, 1, -1, -1, -1, 1, 0, -1, 1, -1, 1, 1, 1, 1]
def A : ZMod 34 → ℤ := fun t => Al.getD t.val 0
def B : ZMod 34 → ℤ := fun t => Bl.getD t.val 0
def C : ZMod 34 → ℤ := fun t => Cl.getD t.val 0
def D : ZMod 34 → ℤ := fun t => Dl.getD t.val 0

theorem weight : paf A 0 + paf B 0 + paf C 0 + paf D 0 = 68 := by decide

theorem pafs : ∀ s : ZMod 34, s ≠ 0 → paf A s + paf B s + paf C s + paf D s = 0 := by
  decide

/-- The 136 x 136 matrix `W` with `W Wᵀ = 68 I`. -/
theorem gram : gs A B C D * (gs A B C D).transpose = (68 : ℤ) • (1 : Matrix _ _ ℤ) :=
  gs_gram A B C D 68 weight pafs

end W136_68

end GSW
