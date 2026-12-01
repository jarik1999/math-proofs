import ShiftedPairSums.Unshifted
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.Inductions

/-!
# Pair sums with a fixed shift from the size of the set

The index `n` allows the empty interval, and the target sum is formed in ℤ.
The result for shift zero is the prior theorem in `Unshifted`.
-/

namespace ShiftedPairSums

open Finset
open scoped Polynomial
noncomputable section

/-- Distinct members of `s` may not sum to its cardinality plus `c`. -/
def Admissible (c : ℤ) (s : Finset ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (x : ℤ) + y ≠ (s.card : ℤ) + c

/-- The actual subsets of the interval that pass the forbidden-pair test. -/
def family (c : ℤ) (n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Icc 1 n).powerset.filter (Admissible c)

def count (c : ℤ) (n : ℕ) : ℕ := (family c n).card

def series (c : ℤ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (count c n : ℚ))

/-- A quotient of rational-coefficient polynomials, with denominator normalized at zero. -/
def Rational (F : PowerSeries ℚ) : Prop :=
  ∃ P Q : ℚ[X], Q.coeff 0 = 1 ∧ (Q : PowerSeries ℚ) * F = (P : PowerSeries ℚ)

/-- The denominator from the unshifted enumeration. -/
def baseDenominator : ℚ[X] :=
  1 - 2 * Polynomial.X + Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4

/-- A uniform choice of denominator. Negative shifts require at most `-c` extra factors. -/
def denominator (c : ℤ) : ℚ[X] :=
  baseDenominator * (1 - Polynomial.X) ^ (-c).toNat

private def HasDenominator (F : PowerSeries ℚ) (Q : ℚ[X]) : Prop :=
  ∃ P : ℚ[X], (Q : PowerSeries ℚ) * F = (P : PowerSeries ℚ)

open D5.S3.Combinatorics.CardinalitySumAvoidingSubsets in
private theorem base_formula : HasDenominator (series 0) baseDenominator := by
  have hcount (n : ℕ) : count 0 n = a n := by
    classical
    unfold count family a admissibleFamily
    congr 1
    apply filter_congr
    intro s _
    simp only [Admissible, add_zero, ← Nat.cast_add, ne_eq, Int.natCast_inj]
  let x := (Polynomial.X : ℚ[X])
  refine ⟨1 + x ^ 2 - x ^ 3, ?_⟩
  have htwo : ((2 : ℚ[X]) : PowerSeries ℚ) = 2 := map_ofNat Polynomial.coeToPowerSeries.ringHom 2
  simpa [baseDenominator, x, series, hcount, htwo] using result

private theorem without_top {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Icc 1 n) :
    n + 1 ∉ s := fun h => (Nat.not_succ_le_self n) (mem_Icc.mp (hs h)).2

/-- Reflection about `t / 2` pairs the integers strictly between zero and `t`. -/
private theorem half_bound (s : Finset ℕ) (t : ℕ)
    (hs : ∀ x ∈ s, 0 < x ∧ x < t)
    (hp : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → x + y ≠ t) :
    s.card ≤ t / 2 := by
  let f (x : ℕ) := min x (t - x)
  have maps : Set.MapsTo f (s : Set ℕ) (Icc 1 (t / 2) : Finset ℕ) := by
    intro x hx
    have := hs x hx
    apply mem_Icc.mpr
    dsimp [f]
    omega
  have inj : Set.InjOn f (s : Set ℕ) := by
    intro x hx y hy he
    have hx' := hs x hx
    have hy' := hs y hy
    by_contra hne
    have := hp x hx y hy hne
    dsimp [f] at he
    omega
  simpa using card_le_card_of_injOn f maps inj

private theorem no_top_pair (c : ℤ) (n : ℕ) (hn : 2 * c < (n : ℤ))
    {s : Finset ℕ} (hs : s ⊆ Icc 1 n) (h : Admissible (c + 1) s)
    {y : ℕ} (hy : y ∈ s) :
    (n : ℤ) + 1 + y ≠ (s.card : ℤ) + (c + 1) := by
  intro he
  have hypos := (mem_Icc.mp (hs hy)).1
  have hb := half_bound s (n + 1 + y)
    (fun x hx => by
      have := mem_Icc.mp (hs hx)
      omega)
    (fun x hx z hz hxz => by
      have := h x hx z hz hxz
      omega)
  omega

private theorem insert_iff (c : ℤ) (n : ℕ) (hn : 2 * c < (n : ℤ))
    {s : Finset ℕ} (hs : s ⊆ Icc 1 n) :
    Admissible c (insert (n + 1) s) ↔ Admissible (c + 1) s := by
  have hc : ((insert (n + 1) s).card : ℤ) + c = (s.card : ℤ) + (c + 1) := by
    rw [card_insert_of_notMem (without_top hs), Nat.cast_add_one]
    ring
  constructor
  · intro h x hx y hy hxy
    rw [← hc]
    exact h x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy
  · intro h x hx y hy hxy
    rw [hc]
    rcases mem_insert.mp hx with rfl | hx
    · have hy' := mem_of_mem_insert_of_ne hy (Ne.symm hxy)
      simpa using no_top_pair c n hn hs h hy'
    · rcases mem_insert.mp hy with rfl | hy
      · simpa [add_comm (x : ℤ)] using no_top_pair c n hn hs h hx
      · exact h x hx y hy hxy

/-- Split by whether the subset contains the new greatest element. -/
theorem count_step (c : ℤ) (n : ℕ) (hn : 2 * c < (n : ℤ)) :
    count c (n + 1) = count c n + count (c + 1) n := by
  classical
  have split : family c (n + 1) = family c n ∪ (family (c + 1) n).image (insert (n + 1)) := by
    unfold family
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (show 1 ≤ n + 1 by omega),
      powerset_insert, filter_union, filter_image]
    congr 2
    apply filter_congr
    exact fun s hs => insert_iff c n hn (mem_powerset.mp hs)
  have omits {d : ℤ} {u : Finset ℕ} (hu : u ∈ family d n) : n + 1 ∉ u :=
    without_top (mem_powerset.mp (mem_filter.mp hu).1)
  have hd : Disjoint (family c n) ((family (c + 1) n).image (insert (n + 1))) := by
    apply Finset.disjoint_left.mpr
    rintro t ht hi
    obtain ⟨s, _, rfl⟩ := mem_image.mp hi
    exact omits ht (mem_insert_self _ _)
  have hinj : Set.InjOn (insert (n + 1)) (family (c + 1) n : Set (Finset ℕ)) := by
    intro s hs t ht he
    simpa [omits hs, omits ht] using congrArg (fun u : Finset ℕ => u.erase (n + 1)) he
  simp only [count, split, card_union_of_disjoint hd, card_image_of_injOn hinj]

private theorem correction (c : ℤ) :
    ∃ E : ℚ[X], (1 - PowerSeries.X) * series c - PowerSeries.X * series (c + 1) =
      (E : PowerSeries ℚ) := by
  let F := (1 - PowerSeries.X) * series c - PowerSeries.X * series (c + 1)
  let N := 2 * c.toNat + 2
  refine ⟨PowerSeries.trunc N F, ?_⟩
  change F = _
  ext m
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with hm
  · rfl
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by dsimp [N] at hm; omega)
    have htail := count_step c m (by dsimp [N] at hm; omega)
    simp only [F, sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, series,
      PowerSeries.coeff_mk]
    simp [Nat.succ_eq_add_one, htail]

private theorem cancel_X {F : PowerSeries ℚ} {P : ℚ[X]}
    (h : PowerSeries.X * F = (P : PowerSeries ℚ)) :
    F = (P.divX : PowerSeries ℚ) := by
  ext n
  simpa only [Polynomial.coeff_coe, Polynomial.coeff_divX, PowerSeries.coeff_succ_X_mul]
    using congrArg (PowerSeries.coeff (n + 1)) h

private theorem raise_shift (c : ℤ) (Q : ℚ[X]) (h₀ : HasDenominator (series c) Q) :
    HasDenominator (series (c + 1)) Q := by
  obtain ⟨E, hE⟩ := correction c
  obtain ⟨P, h⟩ := h₀
  let R : ℚ[X] := (1 - Polynomial.X) * P - Q * E
  refine ⟨R.divX, cancel_X ?_⟩
  dsimp [R]
  push_cast
  linear_combination (1 - PowerSeries.X) * h - (Q : PowerSeries ℚ) * hE

private theorem lower_shift (c : ℤ) (Q : ℚ[X]) (h₁ : HasDenominator (series (c + 1)) Q) :
    HasDenominator (series c) (Q * (1 - Polynomial.X)) := by
  obtain ⟨E, hE⟩ := correction c
  obtain ⟨P, h⟩ := h₁
  refine ⟨Q * E + Polynomial.X * P, ?_⟩
  push_cast
  linear_combination (Q : PowerSeries ℚ) * hE + PowerSeries.X * h

/-- An explicit denominator for the ordinary generating function at every integer shift. -/
theorem denominator_formula (c : ℤ) :
    ∃ P : ℚ[X], (denominator c : PowerSeries ℚ) * series c = (P : PowerSeries ℚ) := by
  change HasDenominator (series c) (denominator c)
  refine Int.induction_on c ?_ ?_ ?_
  · simpa [denominator] using base_formula
  · intro i ih
    have hu := raise_shift (i : ℤ) (denominator i) ih
    simpa only [denominator, show (-(i + 1 : ℤ)).toNat = 0 by omega,
      show (-(i : ℤ)).toNat = 0 by omega] using hu
  · intro i ih
    have hd := lower_shift (-(i : ℤ) - 1) (denominator (-i)) (by simpa using ih)
    simpa only [denominator, neg_neg, Int.toNat_natCast,
      show (-(-(i : ℤ) - 1)).toNat = i + 1 by omega, pow_succ, mul_assoc] using hd

/-- The shifted cardinality-sum avoidance count has a rational generating function for every
integer shift. -/
theorem all_integer_shifts (c : ℤ) : Rational (series c) := by
  obtain ⟨P, h⟩ := denominator_formula c
  refine ⟨P, denominator c, ?_, h⟩
  simp [denominator, baseDenominator, Polynomial.coeff_zero_eq_eval_zero]

end
end ShiftedPairSums
