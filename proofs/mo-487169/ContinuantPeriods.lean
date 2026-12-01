import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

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
    simp only [Int.ofNat_eq_natCast, v, show (↑(n + 1 : ℕ) : ℤ) + 1 = ↑(n + 2 : ℕ) by omega,
      show (↑(n + 1 : ℕ) : ℤ) - 1 = ↑n by omega, Int.natAbs_natCast, a]
    simp
  | .negSucc n =>
    simp only [Int.negSucc_eq, v, show -(↑n + 1 : ℤ) + 1 = -↑n by omega,
      show -(↑n + 1 : ℤ) - 1 = -↑(n + 2 : ℕ) by omega, Int.natAbs_neg, Int.natAbs_natCast]
    simp only [← Int.natCast_succ, Int.natAbs_natCast, a, Int.cast_neg, Int.cast_natCast,
      Nat.cast_add, Nat.cast_mul]
    push_cast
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

private theorem mirror (N i : ℕ) : v N ((N : ℤ) + i) = v N ((N : ℤ) - i) :=
  mirror_at N N (by simp) (by simp) i

private theorem period_of_mirror (N c : ℕ)
    (symm : ∀ i : ℕ, v N ((c : ℤ) + i) = v N ((c : ℤ) - i)) : IsPeriod N a (2 * c) := by
  intro n
  have h := symm (c + n)
  rw [show (c : ℤ) + ↑(c + n) = ↑(n + 2 * c) by omega,
    show (c : ℤ) - ↑(c + n) = -(n : ℤ) by omega] at h
  simpa only [v, Int.natAbs_neg, Int.natAbs_natCast] using h

private theorem reflect_period (N : ℕ) : IsPeriod N a (2 * N) :=
  period_of_mirror N N (mirror N)

private theorem full_dvd (N t : ℕ) (h : IsPeriod N a t) : N ∣ t := by
  have h0 : (a t : ZMod N) = 0 := by simpa [a] using h 0
  have h1 : (a (t + 1) : ZMod N) = 1 := by simpa [add_comm, a] using h 1
  have h2 : (a (t + 2) : ZMod N) = 1 := by
    simpa only [add_comm 2 t, show a 2 = 1 from rfl, Nat.cast_one] using h 2
  simpa [a, h0, h1, ZMod.natCast_eq_zero_iff] using h2

private theorem even_period (N : ℕ) : IsPeriod N evenTerms N :=
  fun n => by simpa only [evenTerms, Nat.mul_add] using reflect_period N (2 * n)

private theorem pattern (N : ℕ) (c : ℤ)
    (left : v N (c - 2) = 1) (mid : v N c = 0) (right : v N (c + 2) = 1) :
    2 * (c : ZMod N) = 0 := by
  have hmid : v N (c + 1) = v N (c - 1) := by simpa [mid] using v_step N c
  have hl : (0 : ZMod N) = (c - 1 : ZMod N) * v N (c - 1) + 1 := by
    simpa [sub_sub, left, mid] using v_step N (c - 1)
  have hr : (1 : ZMod N) = (c + 1 : ZMod N) * v N (c - 1) := by
    simpa [add_assoc, right, mid, hmid] using v_step N (c + 1)
  linear_combination (c - 1 : ZMod N) * hr - (c + 1 : ZMod N) * hl

private theorem even_before (N : ℕ) (hN : 0 < N) : (evenTerms (N - 1) : ZMod N) = 1 := by
  by_cases small : N = 1
  · subst N
    exact Subsingleton.elim _ _
  · have h := mirror N (N - 2)
    rw [show (N : ℤ) + ↑(N - 2) = ↑(2 * (N - 1) : ℕ) by omega,
      show (N : ℤ) - ↑(N - 2) = 2 by omega] at h
    simpa only [v, Int.natAbs_natCast, evenTerms, show a (2 : ℤ).natAbs = 1 from rfl,
      Nat.cast_one] using h

/-- Every period of the even-indexed terms modulo a positive N satisfies N ∣ 4t. -/
theorem modulus_dvd_four_mul_even_period (N t : ℕ) (hN : 0 < N) (h : IsPeriod N evenTerms t) :
    N ∣ 4 * t := by
  have hl := (h (N - 1)).trans (even_before N hN)
  have hm : (evenTerms (N + t) : ZMod N) = 0 :=
    (h N).trans (by simpa only [zero_add, show evenTerms 0 = 0 from rfl, Nat.cast_zero]
      using even_period N 0)
  have hr : (evenTerms (1 + N + t) : ZMod N) = 1 :=
    ((h (1 + N)).trans (even_period N 1)).trans (by simp [evenTerms, a])
  have hp := pattern N (↑(2 * (N + t) : ℕ))
  rw [show (↑(2 * (N + t) : ℕ) : ℤ) - 2 = ↑(2 * (N - 1 + t) : ℕ) by omega,
    show (↑(2 * (N + t) : ℕ) : ℤ) + 2 = ↑(2 * (1 + N + t) : ℕ) by omega] at hp
  have hz := hp hl hm hr
  apply (ZMod.natCast_eq_zero_iff (4 * t) N).mp
  norm_num [← mul_assoc] at hz ⊢
  exact hz

private theorem two_mul_le_of_period (N t : ℕ) (ht : 0 < t)
    (h : IsPeriod N a t) (hn : ¬ IsPeriod N a N) : 2 * N ≤ t := by
  obtain ⟨k, rfl⟩ := full_dvd N t h
  match k with
  | 0 => simp at ht
  | 1 => exact (hn (by simpa using h)).elim
  | k + 2 => simp [Nat.mul_add, Nat.mul_comm N 2]

open Classical in
/-- The first conjecture of MathOverflow 487169, for every positive modulus. -/
theorem full_least_period (N : ℕ) (hN : 0 < N) :
    IsLeastPeriod N a N ∨ IsLeastPeriod N a (2 * N) :=
  if h : IsPeriod N a N then
    Or.inl ⟨hN, h, fun t ht hper => Nat.le_of_dvd ht (full_dvd N t hper)⟩
  else
    Or.inr ⟨Nat.mul_pos (by decide) hN, reflect_period N,
      fun t ht hper => two_mul_le_of_period N t ht hper h⟩

/-- The second conjecture of MathOverflow 487169, including modulus one. -/
theorem even_least_period (N : ℕ) (hN : Odd N) : IsLeastPeriod N evenTerms N :=
  ⟨hN.pos, even_period N, fun t ht hper =>
    Nat.le_of_dvd ht ((hN.coprime_two_right.mul_right hN.coprime_two_right).dvd_of_dvd_mul_left
      (modulus_dvd_four_mul_even_period N t hN.pos hper))⟩

/-- A residue can be looked up using a table indexed from 0 through 2N-1. -/
theorem index_reduction (N m : ℕ) : a m % N = a (m % (2 * N)) % N := by
  have h : Function.Periodic (fun j : ℕ => (a j : ZMod N)) (2 * N) := reflect_period N
  have heq := h.nat_mul (m / (2 * N)) (m % (2 * N))
  simpa only [Nat.cast_id, Nat.mul_comm (m / (2 * N)), Nat.mod_add_div,
    ZMod.natCast_eq_natCast_iff'] using heq

private theorem term_even_iff (k : ℕ) : 2 ∣ a k ↔ 4 ∣ k := by
  have h : a k % 2 = a (k % 4) % 2 := index_reduction 2 k
  simp only [Nat.dvd_iff_mod_eq_zero, h]
  have bound : k % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases k % 4 <;> decide

/-- For an even modulus N = 2k, N itself is a period exactly when 8 divides N. -/
theorem even_modulus_period_iff (k : ℕ) (hk : 0 < k) :
    IsPeriod (2 * k) a (2 * k) ↔ 4 ∣ k := by
  have center : ((k : ZMod (2 * k)) * v (2 * k) k = 0) ↔ 4 ∣ k :=
    calc
      _ ↔ 2 * k ∣ k * a k := by
        simpa only [v, Int.natAbs_natCast, Nat.cast_mul] using
          ZMod.natCast_eq_zero_iff (k * a k) (2 * k)
      _ ↔ 2 ∣ a k := by
        simpa only [Nat.mul_comm 2 k] using Nat.mul_dvd_mul_iff_left (b := 2) (c := a k) hk
      _ ↔ 4 ∣ k := term_even_iff k
  rw [← center]
  constructor
  · intro h
    have hm := mirror (2 * k) (k - 1)
    rw [show (↑(2 * k) : ℤ) + ↑(k - 1) = ↑(k - 1 + 2 * k : ℕ) by omega,
      show (↑(2 * k) : ℤ) - ↑(k - 1) = ↑k + 1 by omega] at hm
    have neighbors : v (2 * k) (↑k + 1) = v (2 * k) (↑k - 1) := by
      rw [show (↑k : ℤ) - 1 = ↑(k - 1 : ℕ) by omega]
      exact hm.symm.trans (h (k - 1))
    simpa [neighbors] using (v_step (2 * k) (k : ℤ)).symm
  · intro h
    apply period_of_mirror (2 * k) k
    have opposite : (k : ZMod (2 * k)) + k = 0 := by
      simpa only [two_mul, Nat.cast_add] using (ZMod.natCast_self (2 * k))
    exact mirror_at (2 * k) k opposite h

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
