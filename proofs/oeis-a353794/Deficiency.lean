import Abundancy

namespace PrimeSupport

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Below ordinary abundancy 13/5, an exception is perfect or is deficient-perfect
with omitted divisor exactly one third or one ninth of the input. -/
theorem deficiency_criterion {m : ℕ} (hm : 1 < m) (ho : Odd m) (hu : abundancy m < 13/5) :
    F m ∣ F (σ 1 m) ↔ σ 1 m = 2*m ∨
      ∃ d : ℕ, (m = 3*d ∨ m = 9*d) ∧ σ 1 m + d = 2*m := by
  rw [abundancy_below_thirteen_fifths hm ho hu]
  simp only [List.mem_cons, List.not_mem_nil, or_false, abundancy]
  have h0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [div_eq_div_iff h0 (by norm_num : (3:ℚ) ≠ 0), div_eq_div_iff h0 (by norm_num : (9:ℚ) ≠ 0), div_eq_iff h0]
  norm_cast
  constructor
  · rintro (h | h | h)
    · exact Or.inr ⟨m/3, Or.inl (by omega), by omega⟩
    · exact Or.inr ⟨m/9, Or.inr (by omega), by omega⟩
    · exact Or.inl h
  · rintro (h | ⟨d, h | h, he⟩) <;> omega

/-- At inputs coprime to 3 below this bound, the divisibility is exactly perfection. -/
theorem exception_iff_perfect_of_three_not_dvd {m : ℕ} (hm : 1 < m) (ho : Odd m)
    (hu : abundancy m < 13/5) (ht : ¬ 3 ∣ m) : F m ∣ F (σ 1 m) ↔ σ 1 m = 2*m := by
  rw [deficiency_criterion hm ho hu]
  constructor
  · rintro (h | ⟨d, h | h, _⟩) <;> omega
  · exact Or.inl

/-- The implication used with the published perfect and deficient-perfect classifications.
The two literature inputs are explicit hypotheses. -/
theorem exclude_from_classifications {m : ℕ} (hm : 1 < m) (ho : Odd m)
    (hu : abundancy m < 13/5) (hperfect : σ 1 m ≠ 2*m)
    (hclass : ∀ d : ℕ, d ∣ m → d < m → σ 1 m + d = 2*m → m = 9018009 ∧ d = 819) :
    ¬ F m ∣ F (σ 1 m) := by
  intro he
  obtain h | ⟨d, hr, hs⟩ := (deficiency_criterion hm ho hu).mp he
  · exact hperfect h
  · have hdm : d ∣ m := by rcases hr with h | h <;> rw [h] <;> exact dvd_mul_left _ _
    obtain ⟨_, _⟩ := hclass d hdm (by rcases hr with h | h <;> omega) hs
    omega

end PrimeSupport
