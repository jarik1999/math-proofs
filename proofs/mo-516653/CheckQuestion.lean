import SixPowers

/-! Checks the public statements against the original MathOverflow question
and derives the finite-list congruence corollary. Compile the main proof as
the module `SixPowers` first. -/

#check @SixPowers.lt_of_increments
#check @SixPowers.ordered
#check @SixPowers.solutions_iff
#check @SixPowers.signed_solutions_iff
#check @SixPowers.integer_solutions_iff
#check @SixPowers.congruence_iff
#check @SixPowers.fixed_modulus_has_distinct_triples

-- The original question asks for three distinct integers.
example (a b c : ℤ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (distinct : a ≠ b ∧ b ≠ c ∧ a ≠ c) :
    a ^ c.toNat + c ^ b.toNat - b ^ a.toNat ≠
      c ^ a.toNat - b ^ c.toNat + a ^ b.toNat :=
  fun h => distinct.2.2 ((SixPowers.integer_solutions_iff ha hb hc).mp h)

-- Conversely, any admissible a and b give a solution when c = a.
example (a b : ℤ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a ^ a.toNat + a ^ b.toNat - b ^ a.toNat =
      a ^ a.toNat - b ^ a.toNat + a ^ b.toNat :=
  (SixPowers.integer_solutions_iff ha hb ha).mpr rfl

-- On the diagonal (2, 3, 2), the right side contains 4 - 9.
example : (2 : ℤ) ^ 2 + 2 ^ 3 - 3 ^ 2 = 3 ∧
    (2 : ℤ) ^ 2 - 3 ^ 2 + 2 ^ 3 = 3 := by decide

/-- Every fixed finite list of moduli admits a single strictly increasing triple
passing all its tests. Using twice the product also covers the empty list. -/
theorem SixPowers.finite_moduli_have_distinct_triples (moduli : List ℕ)
    (hm : ∀ p ∈ moduli, 2 ≤ p) :
    ∃ a b c : ℕ, 2 ≤ a ∧ a < b ∧ b < c ∧
      ∀ p ∈ moduli, Nat.ModEq p (a ^ c + c ^ b + b ^ c) (c ^ a + a ^ b + b ^ a) := by
  have hpos : 0 < moduli.prod :=
    List.prod_pos fun p hp => lt_of_lt_of_le (by decide : 0 < 2) (hm p hp)
  obtain ⟨a, b, c, ha, hab, hbc, h⟩ :=
    SixPowers.fixed_modulus_has_distinct_triples (2 * moduli.prod) (by omega)
  exact ⟨a, b, c, ha, hab, hbc, fun p hp =>
    Nat.ModEq.of_dvd (dvd_mul_of_dvd_right (List.dvd_prod hp) 2) h⟩

#print axioms SixPowers.finite_moduli_have_distinct_triples
