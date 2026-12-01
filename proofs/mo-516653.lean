import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith

/-! # The six-term exponential equation from MathOverflow 516653

Classifies all triples of integers at least two via the equivalent equation on
natural numbers, then recovers the formulation using integer subtraction.
-/

namespace SixPowers

private theorem cross_ge_three {a c : ℕ} (ha : 3 ≤ a) (hac : a ≤ c) :
    c ^ a ≤ a ^ c := by
  have hₐ : Real.exp 1 ≤ (a : ℝ) := Real.exp_one_lt_three.le.trans (by exact_mod_cast ha)
  have hₐc : (a : ℝ) ≤ c := by exact_mod_cast hac
  have h := Real.log_div_self_antitoneOn hₐ (hₐ.trans hₐc) hₐc
  have ha_pos := (Real.exp_pos 1).trans_le hₐ
  have hcross := (div_le_div_iff₀ (ha_pos.trans_le hₐc) ha_pos).mp h
  exact_mod_cast Real.le_pow_of_log_le (n := c) (x := (c : ℝ) ^ a) ha_pos
    (by simpa only [Real.log_pow, mul_comm] using hcross)

private theorem square_le_two_pow {c : ℕ} (hc : 4 ≤ c) : c ^ 2 ≤ 2 ^ c := by
  induction c, hc using Nat.le_induction with
  | base => decide
  | succ c hc ih =>
    rw [pow_succ 2 c]
    nlinarith [Nat.mul_le_mul_left c hc]

private theorem cross_le_one_more {a c : ℕ} (ha : 2 ≤ a) (hac : a < c) :
    c ^ a ≤ a ^ c + 1 := by
  by_cases h : 3 ≤ a
  · exact Nat.le_succ_of_le (cross_ge_three h hac.le)
  · obtain rfl : a = 2 := by omega
    by_cases h₃ : c = 3
    · exact h₃ ▸ (by decide)
    · exact Nat.le_succ_of_le (square_le_two_pow (by omega))

/-- Adding two strictly increasing pairs of natural numbers absorbs the
possible one-unit deficit in the comparison of the two powers. -/
theorem lt_of_increments {a c : ℕ} (ha : 2 ≤ a) (hac : a < c)
    {u v w z : ℕ} (huv : u < v) (hwz : w < z) :
    c ^ a + u + w < a ^ c + v + z := by
  have h := cross_le_one_more ha hac
  omega

theorem ordered {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hac : a < c) :
    c ^ a + a ^ b + b ^ a < a ^ c + c ^ b + b ^ c := by
  exact lt_of_increments ha hac (pow_lt_pow_left₀ hac (Nat.zero_le a) (by omega : b ≠ 0))
    (pow_lt_pow_right₀ (by omega : 1 < b) hac)

/-- All solutions of the additive rearrangement, allowing repeated variables. -/
theorem solutions_iff {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    a ^ c + c ^ b + b ^ c = c ^ a + a ^ b + b ^ a ↔ a = c := by
  exact ⟨fun h ↦ le_antisymm
    (le_of_not_gt fun hca ↦ (ordered hc hb hca).ne h)
    (le_of_not_gt fun hac ↦ (ordered ha hb hac).ne' h), fun h ↦ h ▸ rfl⟩

/-- The original equation with subtraction in the integers. -/
theorem signed_solutions_iff {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    (a : ℤ) ^ c + (c : ℤ) ^ b - (b : ℤ) ^ a =
      (c : ℤ) ^ a - (b : ℤ) ^ c + (a : ℤ) ^ b ↔ a = c := by
  rw [← solutions_iff ha hb hc]
  zify
  omega

/-- A version quantified over integer variables. Exponents are natural because
all three integer parameters are positive. -/
theorem integer_solutions_iff {a b c : ℤ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    a ^ c.toNat + c ^ b.toNat - b ^ a.toNat =
      c ^ a.toNat - b ^ c.toNat + a ^ b.toNat ↔ a = c := by
  have h := signed_solutions_iff (a := a.toNat) (b := b.toNat) (c := c.toNat)
    (by omega) (by omega) (by omega)
  simp (disch := omega) only [Int.toNat_of_nonneg] at h
  exact h.trans (by omega)

/-- A sequence of moduli answering the modular part of the question. For
triples bounded by `H`, the two sides are smaller than the modulus. -/
theorem congruence_iff {a b c H : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (haH : a ≤ H) (hbH : b ≤ H) (hcH : c ≤ H) :
    Nat.ModEq (3 * H ^ H + 1) (a ^ c + c ^ b + b ^ c) (c ^ a + a ^ b + b ^ a) ↔
      a = c := by
  have small {x y z : ℕ} (hx : x ≤ H) (hy : y ≤ H) (hz : z ≤ H) :
      x ^ z + z ^ y + y ^ z < 3 * H ^ H + 1 := by
    rw [show 3 * H ^ H = H ^ H + H ^ H + H ^ H by omega]
    apply Nat.lt_succ_of_le
    gcongr <;> omega
  change _ % _ = _ % _ ↔ a = c
  simpa only [Nat.mod_eq_of_lt (small haH hbH hcH), Nat.mod_eq_of_lt (small hcH hbH haH)]
    using solutions_iff ha hb hc

/-- Every single modulus has distinct triples passing the test. -/
theorem fixed_modulus_has_distinct_triples (m : ℕ) (hm : 2 ≤ m) :
    ∃ a b c : ℕ, 2 ≤ a ∧ a < b ∧ b < c ∧
      Nat.ModEq m (a ^ c + c ^ b + b ^ c) (c ^ a + a ^ b + b ^ a) := by
  have unit (k n : ℕ) : (k * m + 1) ^ n ≡ 1 [MOD m] := by
    rw [Nat.ModEq, Nat.pow_mod]
    simp [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m)]
  refine ⟨1 * m + 1, 2 * m + 1, 3 * m + 1, by omega, by omega, by omega, ?_⟩
  refine Nat.ModEq.add (Nat.ModEq.add ?_ ?_) ?_
  all_goals exact (unit _ _).trans (unit _ _).symm

end SixPowers

#print axioms SixPowers.lt_of_increments
#print axioms SixPowers.ordered
#print axioms SixPowers.solutions_iff
#print axioms SixPowers.signed_solutions_iff
#print axioms SixPowers.integer_solutions_iff
#print axioms SixPowers.congruence_iff
#print axioms SixPowers.fixed_modulus_has_distinct_triples
