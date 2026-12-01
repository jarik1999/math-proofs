import Mathlib.Data.Nat.Periodic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Periods of A001040 modulo an integer

The sequence is defined over the natural numbers. Periodicity always starts at
index zero. Signed indices are used only to express its reflection symmetry.
-/
namespace ContinuantPeriods

def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => (n + 1) * a (n + 1) + a n

def evenTerms (n : ℕ) : ℕ := a (2 * n)

def IsPeriod (N : ℕ) (u : ℕ → ℕ) (d : ℕ) : Prop :=
  ∀ n : ℕ, (u (n + d) : ZMod N) = (u n : ZMod N)

def IsLeastPeriod (N : ℕ) (u : ℕ → ℕ) (d : ℕ) : Prop :=
  0 < d ∧ IsPeriod N u d ∧ ∀ t, 0 < t → IsPeriod N u t → d ≤ t

private def v (N : ℕ) (z : ℤ) : ZMod N := a z.natAbs

private theorem v_step (N : ℕ) (z : ℤ) :
    v N (z + 1) = (z : ZMod N) * v N z + v N (z - 1) := by
  match z with
  | .ofNat 0 => simp [v]
  | .ofNat (n + 1) =>
    change (a (n + 2) : ZMod N) = _
    simp [a, v, show (↑n + 1 : ℤ).natAbs = n + 1 from rfl]
  | .negSucc n =>
    simp [v, show Int.negSucc n + 1 = -(n : ℤ) by simp, Int.cast_negSucc, a]
    ring

private theorem mirror_at (N c : ℕ) (opp : (c : ZMod N) + c = 0)
    (center : (c : ZMod N) * v N c = 0) (i : ℕ) :
    v N ((c : ℤ) + i) = v N ((c : ℤ) - i) := by
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one => simpa [center] using v_step N (c : ℤ)
  | more i hi hj =>
    have hp := v_step N ((c : ℤ) + ↑(i + 1))
    have hm := v_step N ((c : ℤ) - ↑(i + 1))
    push_cast at hp hm hj ⊢
    have hc : (c : ZMod N) + (i + 1) = -(c - (i + 1)) := by linear_combination opp
    rw [hc, hj] at hp
    ring_nf at hp hm hi ⊢
    linear_combination hp + hm + hi

private theorem period_at (N c : ℕ) (opp : (c : ZMod N) + c = 0)
    (center : (c : ZMod N) * v N c = 0) : IsPeriod N a (2 * c) := by
  intro n
  have h := mirror_at N c opp center (c + n)
  rw [show (c : ℤ) + ↑(c + n) = ↑(n + 2 * c) by omega,
    show (c : ℤ) - ↑(c + n) = -(n : ℤ) by omega] at h
  simpa only [v, Int.natAbs_neg, Int.natAbs_natCast] using h

private theorem reflect_period (N : ℕ) : IsPeriod N a (2 * N) :=
  period_at N N (by simp) (by simp)

private theorem full_dvd (N t : ℕ) (h : IsPeriod N a t) : N ∣ t := by
  have h0 : (a t : ZMod N) = 0 := by simpa [a] using h 0
  have h1 : (a (t + 1) : ZMod N) = 1 := by simpa [add_comm, a] using h 1
  simpa [add_comm 2 t, a, h0, h1, ZMod.natCast_eq_zero_iff] using h 2

private theorem even_period (N : ℕ) : IsPeriod N evenTerms N :=
  fun n => by simpa only [evenTerms, Nat.mul_add] using reflect_period N (2 * n)

/-- Eliminate the odd-indexed terms between three adjacent even-indexed terms. -/
private theorem even_identity (N j : ℕ) :
    (2 * (j : ZMod N) + 1) * (evenTerms (j + 2) : ZMod N) +
        (2 * j + 3) * (evenTerms j : ZMod N) =
      ((2 * j + 2) ^ 3 + (2 * j + 2)) * (evenTerms (j + 1) : ZMod N) := by
  norm_num [evenTerms, Nat.mul_add, a]
  ring

/-- Every period of the even-indexed terms modulo a positive N satisfies N ∣ 4t. -/
theorem modulus_dvd_four_mul_even_period (N t : ℕ) (hN : 0 < N) (h : IsPeriod N evenTerms t) :
    N ∣ 4 * t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have mid : (evenTerms (k + 1) : ZMod (k + 1)) = 0 := by
    simpa [evenTerms, a] using even_period (k + 1) 0
  have right : (evenTerms (k + 2) : ZMod (k + 1)) = 1 := by
    simpa [add_comm 1 (k + 1), evenTerms, a] using even_period (k + 1) 1
  have hk : (k : ZMod (k + 1)) = -1 :=
    eq_neg_of_add_eq_zero_left (by exact_mod_cast ZMod.natCast_self (k + 1))
  -- At the zero in the middle, the identity gives the missing left neighbor.
  have left : (evenTerms k : ZMod (k + 1)) = 1 := by
    linear_combination (norm := (rw [hk, mid, right]; ring)) even_identity (k + 1) k
  have shifted := even_identity (k + 1) (k + t)
  rw [add_right_comm k t 2, add_right_comm k t 1, h, h, h,
    mid, left, right, Nat.cast_add, hk] at shifted
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination shifted

open Classical in
/-- The first conjecture of MathOverflow 487169, for every positive modulus. -/
theorem full_least_period (N : ℕ) (hN : 0 < N) :
    IsLeastPeriod N a N ∨ IsLeastPeriod N a (2 * N) :=
  if h : IsPeriod N a N then
    Or.inl ⟨hN, h, fun t ht hper => Nat.le_of_dvd ht (full_dvd N t hper)⟩
  else
    Or.inr ⟨Nat.mul_pos (by decide) hN, reflect_period N,
      fun t ht hper => le_of_not_gt fun hlt =>
        h (Nat.eq_of_dvd_of_lt_two_mul ht.ne' (full_dvd N t hper) hlt ▸ hper)⟩

/-- The second conjecture of MathOverflow 487169, including modulus one. -/
theorem even_least_period (N : ℕ) (hN : Odd N) : IsLeastPeriod N evenTerms N :=
  ⟨hN.pos, even_period N, fun t ht hper =>
    Nat.le_of_dvd ht ((hN.coprime_two_right.pow_right 2).dvd_of_dvd_mul_left
      (modulus_dvd_four_mul_even_period N t hN.pos hper))⟩

/-- A residue can be looked up using a table indexed from 0 through 2N-1. -/
theorem index_reduction (N m : ℕ) : a m % N = a (m % (2 * N)) % N := by
  have h : Function.Periodic (fun j : ℕ => (a j : ZMod N)) (2 * N) := reflect_period N
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp (h.map_mod_nat m).symm

private theorem term_even_iff (k : ℕ) : 2 ∣ a k ↔ 4 ∣ k := by
  have h : a k % 2 = a (k % 4) % 2 := index_reduction 2 k
  simp only [Nat.dvd_iff_mod_eq_zero, h]
  have bound : k % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases k % 4 <;> decide

/-- For an even modulus N = 2k, N itself is a period exactly when 8 divides N. -/
theorem even_modulus_period_iff (k : ℕ) (hk : 0 < k) :
    IsPeriod (2 * k) a (2 * k) ↔ 4 ∣ k := by
  have center : ((k : ZMod (2 * k)) * v (2 * k) k = 0) ↔ 4 ∣ k := by
    change (k : ZMod (2 * k)) * (a k : ZMod (2 * k)) = 0 ↔ _
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, Nat.mul_comm 2 k,
      Nat.mul_dvd_mul_iff_left hk, term_even_iff]
  rw [← center]
  constructor
  · intro h
    have hm := mirror_at (2 * k) (2 * k) (by simp) (by simp) (k - 1)
    rw [show (↑(2 * k) : ℤ) + ↑(k - 1) = ↑(k - 1 + 2 * k : ℕ) by omega,
      show (↑(2 * k) : ℤ) - ↑(k - 1) = ↑k + 1 by omega] at hm
    have neighbors : v (2 * k) (↑k + 1) = v (2 * k) (↑k - 1) := by
      rw [show (↑k : ℤ) - 1 = ↑(k - 1 : ℕ) by omega]
      exact hm.symm.trans (h (k - 1))
    simpa [neighbors] using (v_step (2 * k) (k : ℤ)).symm
  · intro h
    have opposite : (k : ZMod (2 * k)) + k = 0 := by
      simpa only [two_mul, Nat.cast_add] using (ZMod.natCast_self (2 * k))
    exact period_at (2 * k) k opposite h

/-- A modulus larger than the term can require an output with at least n+1 bits. -/
theorem large_output (n : ℕ) : 2 ^ n ≤ a (n + 2) % (a (n + 2) + 1) := by
  rw [Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
  induction n with
  | zero => decide
  | succ n ih =>
    calc
      2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' _ _
      _ ≤ (n + 2) * a (n + 2) := Nat.mul_le_mul (by omega) ih
      _ ≤ a (n + 1 + 2) := Nat.le_add_right _ _

end ContinuantPeriods
