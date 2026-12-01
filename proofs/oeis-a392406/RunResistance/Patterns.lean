import RunResistance.Checker

namespace RunResistance

def tests (s : Word) : List ℕ → List Test
  | [] => []
  | n :: ns =>
    let t := s ++ [(n : ℤ)]
    ⟨s, t, false⟩ :: ((if n = 2 then [⟨s, s ++ [1], true⟩] else []) ++ tests t ns)


structure Pattern where
  word : List ℕ
  depth : ℕ
  keep : List ℕ
def chosen (b : Pattern) := (tests [] b.word).filter fun t => b.keep.contains (2 * t.left.length + t.same.toNat)
def valid (b : Pattern) := !(possible b.depth (prune (chosen b)))
/-- Each entry records a forbidden word, an encoding depth, and the necessary comparisons used. -/
def casesTable : List Pattern :=
  [⟨[1,1,1,1], 2, [2,6]⟩,
   ⟨[1,2,1,2], 3, [0,2,3,6]⟩,
   ⟨[2,2,2,2], 2, [2,6]⟩,
   ⟨[1,1,1,2,2], 2, [8]⟩,
   ⟨[1,2,1,1,1], 2, [8]⟩,
   ⟨[2,1,2,2,2], 2, [8]⟩,
   ⟨[2,2,1,1,2], 2, [6,9]⟩,
   ⟨[2,2,2,1,1], 2, [8]⟩,
   ⟨[1,1,2,1,1,2], 4, [2,4,5,10]⟩,
   ⟨[2,2,1,2,2,1], 4, [4,6,9,10]⟩,
   ⟨[2,2,2,1,2,1], 3, [2,10]⟩,
   ⟨[1,1,2,2,1,2,2], 3, [6,10,13]⟩,
   ⟨[2,1,2,2,1,2,1], 3, [12]⟩,
   ⟨[2,2,1,2,1,1,2], 4, [0,3,4,6,7,8,12]⟩,
   ⟨[1,2,1,1,2,2,1,1,1,2], 4, [0,2,3,4,8,18]⟩]


section
set_option cbv.warning false
set_option cbv.maxSteps 40000000
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem row1 : valid ⟨[1,1,1,1], 2, [2,6]⟩ = true := by decide_cbv
private theorem row2 : valid ⟨[1,2,1,2], 3, [0,2,3,6]⟩ = true := by decide_cbv
private theorem row3 : valid ⟨[2,2,2,2], 2, [2,6]⟩ = true := by decide_cbv
private theorem row4 : valid ⟨[1,1,1,2,2], 2, [8]⟩ = true := by decide_cbv
private theorem row5 : valid ⟨[1,2,1,1,1], 2, [8]⟩ = true := by decide_cbv
private theorem row6 : valid ⟨[2,1,2,2,2], 2, [8]⟩ = true := by decide_cbv
private theorem row7 : valid ⟨[2,2,1,1,2], 2, [6,9]⟩ = true := by decide_cbv
private theorem row8 : valid ⟨[2,2,2,1,1], 2, [8]⟩ = true := by decide_cbv
private theorem row9 : valid ⟨[1,1,2,1,1,2], 4, [2,4,5,10]⟩ = true := by decide_cbv
private theorem row10 : valid ⟨[2,2,1,2,2,1], 4, [4,6,9,10]⟩ = true := by decide_cbv
private theorem row11 : valid ⟨[2,2,2,1,2,1], 3, [2,10]⟩ = true := by decide_cbv
private theorem row12 : valid ⟨[1,1,2,2,1,2,2], 3, [6,10,13]⟩ = true := by decide_cbv
private theorem row13 : valid ⟨[2,1,2,2,1,2,1], 3, [12]⟩ = true := by decide_cbv
private theorem row14 : valid ⟨[2,2,1,2,1,1,2], 4, [0,3,4,6,7,8,12]⟩ = true := by decide_cbv
private theorem row15 : valid ⟨[1,2,1,1,2,2,1,1,1,2], 4, [0,2,3,4,8,18]⟩ = true := by decide_cbv

end

theorem all_valid : casesTable.all valid = true := by
  simp [casesTable, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

def forbidden := casesTable.map Pattern.word

end RunResistance
