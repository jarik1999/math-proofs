import Mathlib

/-!
# A392406: Termination of runs-resistance extensions

Source: https://oeis.org/A392406
Credit: @i-kacba
Imported definitions from lefttosolve2/open-math-agents PR 110823, commit
f2b54999f304362adf73a16da45363a758817514. The proposed declaration is proved in
RunResistance.lean. The definitions and their termination argument are unchanged.

Starting with a nonempty finite integer sequence, repeatedly append the number of
run-length encodings needed to reach a singleton. The conjecture is that every
seed eventually reaches the stopping criterion described in the entry.
-/

namespace OMA.S_oeis_a392406

/-- The lengths of the maximal constant runs, in their original order. -/
def runLengths (s : List ℤ) : List ℤ :=
  (s.splitBy (· == ·)).map fun run => (run.length : ℤ)

/-- The number of encodings needed to reach a singleton, with value zero on the empty list. -/
def resistance (s : List ℤ) : ℕ :=
  if 1 < s.length then
    1 + resistance (runLengths s)
  else
    0
termination_by s.length + (runLengths s).length
decreasing_by
  -- Encoding never increases length. If it preserves length, its output is
  -- all ones and the following encoding is a singleton.
  have groupLengths_spec (groups : List (List ℤ)) (h : [] ∉ groups) :
      groups.length ≤ groups.flatten.length ∧
        (groups.length = groups.flatten.length →
          groups.map (fun run => (run.length : ℤ)) = List.replicate groups.length 1) := by
    induction groups with
    | nil => simp
    | cons run rest ih =>
      have hrun : 0 < run.length := List.length_pos_iff.mpr (by
        intro he
        exact h (by simp [he]))
      have ⟨hle, heq⟩ := ih (fun hm => h (List.mem_cons_of_mem _ hm))
      simp only [List.length_cons, List.flatten_cons, List.length_append, List.map_cons,
        List.replicate_succ]
      refine ⟨by omega, fun hlength => ?_⟩
      have hOne : run.length = 1 := by omega
      rw [hOne, heq (by omega)]
      rfl
  have runLengths_spec (s : List ℤ) :
      (runLengths s).length ≤ s.length ∧
        ((runLengths s).length = s.length →
          runLengths s = List.replicate (runLengths s).length 1) := by
    simpa only [runLengths, List.length_map, List.flatten_splitBy] using
      groupLengths_spec (s.splitBy (· == ·)) (List.nil_notMem_splitBy _ _)
  have ⟨hle, hrep⟩ := runLengths_spec s
  have hle' := (runLengths_spec (runLengths s)).1
  by_cases he : (runLengths s).length = s.length
  · have hsingle : (runLengths (runLengths s)).length = 1 := by
      have hr := hrep he
      conv_lhs => rw [hr]
      rw [runLengths, List.splitBy_of_isChain]
      · simp
      · simpa [he] using (show s.length ≠ 0 by omega)
      · exact List.isChain_replicate_of_rel _ (by decide)
    omega
  · omega

/-- Append the resistance of the entire current list. -/
def extend (s : List ℤ) : List ℤ :=
  s ++ [(resistance s : ℤ)]

/-- For the current prefix of length `m`, compare its last term with the next
term and test the run lengths of the current prefix. Faye's linked script
confirms that the equality in the criterion concerns the sequence entries. -/
def stoppingCriterion (s : List ℤ) : Prop :=
  1 < s.length ∧ s.getLast? = some (resistance s : ℤ) ∧
    ((runLengths s).length = 1 ∨
      ∃ (p : List ℤ) (a b : ℤ), runLengths s = p ++ [a, b] ∧ a < b)

end OMA.S_oeis_a392406
