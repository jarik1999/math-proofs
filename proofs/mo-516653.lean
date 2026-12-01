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
  have hc_pos := ha_pos.trans_le hₐc
  have hcross := (div_le_div_iff₀ hc_pos ha_pos).mp h
  have hpow : (c : ℝ) ^ a ≤ (a : ℝ) ^ c :=
    (Real.log_le_log_iff (pow_pos hc_pos a) (pow_pos ha_pos c)).mp
      (by simpa only [Real.log_pow, mul_comm] using hcross)
  exact_mod_cast hpow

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
  have h : ((a : ℤ) ^ c + (c : ℤ) ^ b + (b : ℤ) ^ c =
      (c : ℤ) ^ a + (a : ℤ) ^ b + (b : ℤ) ^ a) ↔ a = c := by
    exact_mod_cast solutions_iff ha hb hc
  omega

/-- A version quantified over integer variables. Exponents are natural because
all three integer parameters are positive. -/
theorem integer_solutions_iff {a b c : ℤ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    a ^ c.toNat + c ^ b.toNat - b ^ a.toNat =
      c ^ a.toNat - b ^ c.toNat + a ^ b.toNat ↔ a = c := by
  have h := signed_solutions_iff (a := a.toNat) (b := b.toNat) (c := c.toNat)
    (by omega) (by omega) (by omega)
  simp only [Int.toNat_of_nonneg (by omega : 0 ≤ a), Int.toNat_of_nonneg (by omega : 0 ≤ b),
    Int.toNat_of_nonneg (by omega : 0 ≤ c)] at h
  exact h.trans (by omega)

/-- A sequence of moduli answering the modular part of the question. For
triples bounded by `H`, the two sides are smaller than the modulus. -/
theorem congruence_iff {a b c H : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (haH : a ≤ H) (hbH : b ≤ H) (hcH : c ≤ H) :
    Nat.ModEq (3 * H ^ H + 1) (a ^ c + c ^ b + b ^ c) (c ^ a + a ^ b + b ^ a) ↔
      a = c := by
  have bound {x y : ℕ} (hx : x ≤ H) (hy : y ≤ H) : x ^ y ≤ H ^ H :=
    (pow_le_pow_left₀ (Nat.zero_le x) hx y).trans (pow_le_pow_right₀ (by omega : 1 ≤ H) hy)
  have small {x y z : ℕ} (hx : x ≤ H) (hy : y ≤ H) (hz : z ≤ H) :
      x ^ z + z ^ y + y ^ z < 3 * H ^ H + 1 := by
    linarith only [bound hx hz, bound hz hy, bound hy hz]
  change _ % _ = _ % _ ↔ a = c
  simpa only [Nat.mod_eq_of_lt (small haH hbH hcH), Nat.mod_eq_of_lt (small hcH hbH haH)]
    using solutions_iff ha hb hc

/-- Every single modulus has distinct triples passing the test. -/
theorem fixed_modulus_has_distinct_triples (m : ℕ) (hm : 2 ≤ m) :
    ∃ a b c : ℕ, 2 ≤ a ∧ a < b ∧ b < c ∧
      Nat.ModEq m (a ^ c + c ^ b + b ^ c) (c ^ a + a ^ b + b ^ a) := by
  have one (k : ℕ) : Nat.ModEq m (k * m + 1) 1 := by simp [Nat.ModEq, Nat.add_mod]
  have three {x y z : ℕ} (hx : Nat.ModEq m x 1) (hy : Nat.ModEq m y 1)
      (hz : Nat.ModEq m z 1) : Nat.ModEq m (x ^ z + z ^ y + y ^ z) 3 := by
    simpa using ((hx.pow z).add (hz.pow y)).add (hy.pow z)
  exact ⟨1 * m + 1, 2 * m + 1, 3 * m + 1, by omega, by omega, by omega,
    (three (one 1) (one 2) (one 3)).trans (three (one 3) (one 2) (one 1)).symm⟩

end SixPowers

#print axioms SixPowers.lt_of_increments
#print axioms SixPowers.ordered
#print axioms SixPowers.solutions_iff
#print axioms SixPowers.signed_solutions_iff
#print axioms SixPowers.integer_solutions_iff
#print axioms SixPowers.congruence_iff
#print axioms SixPowers.fixed_modulus_has_distinct_triples
