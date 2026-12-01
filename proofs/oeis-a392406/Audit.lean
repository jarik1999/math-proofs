import RunResistance

open OMA.S_oeis_a392406

-- The conclusion of the pending Left to Solve statement, with its original definitions.
example : ∀ seed : List ℤ, seed ≠ [] →
    ∃ k : ℕ, stoppingCriterion (extend^[k] seed) := RunResistance.termination

#print axioms RunResistance.all_valid
#print axioms RunResistance.no_twelve
#print axioms RunResistance.no_sixteen
#print axioms RunResistance.termination
#print axioms RunResistance.stable_tail
#print axioms RunResistance.eventually_constant
