import ShiftedPairSums

/-! The first declaration spells out the counting problem without the project's abbreviations. -/

open scoped Polynomial
open Classical in
theorem shifted_subset_rationality_audit (c : ℤ) :
    ∃ P Q : ℚ[X], Q.coeff 0 = 1 ∧
      (Q : PowerSeries ℚ) * PowerSeries.mk (fun n : ℕ =>
        ((((Finset.Icc 1 n).powerset.filter (fun S =>
          ∀ (x : ℕ), x ∈ S → ∀ (y : ℕ), y ∈ S →
            x ≠ y → (x : ℤ) + y ≠ (S.card : ℤ) + c)).card : ℕ) : ℚ)) =
      (P : PowerSeries ℚ) := by
  obtain ⟨P, Q, hQ, h⟩ := ShiftedPairSums.all_integer_shifts c
  refine ⟨P, Q, hQ, ?_⟩
  rw [← h]
  congr 1
  apply PowerSeries.ext
  intro n
  simp only [ShiftedPairSums.series, PowerSeries.coeff_mk]
  apply congrArg (fun k : ℕ => (k : ℚ))
  unfold ShiftedPairSums.count ShiftedPairSums.family
  apply congrArg Finset.card
  ext s
  simp only [Finset.mem_filter, ShiftedPairSums.Admissible]

#print axioms shifted_subset_rationality_audit
#print axioms ShiftedPairSums.all_integer_shifts
#print axioms ShiftedPairSums.denominator_formula
#print axioms ShiftedPairSums.count_step
#print axioms D5.S3.Combinatorics.CardinalitySumAvoidingSubsets.result
