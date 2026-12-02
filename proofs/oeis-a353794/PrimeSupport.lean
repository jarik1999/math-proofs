import Mathlib

namespace PrimeSupport

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- The largest prime strictly below p. The value in the empty case is irrelevant. -/
def previous (p : ℕ) := p.primesBelow.sup id

/-- The factor contributed by a prime to OEIS A353791. -/
def weight (p : ℕ) := if p = 2 then 1 else (p - 1) * previous p

def F (m : ℕ) := ∏ p ∈ m.primeFactors, weight p ^ m.factorization p

private theorem prime_max {m : ℕ} (hm : 1 < m) :
    ∃ p ∈ m.primeFactors, ∀ q ∈ m.primeFactors, q ≤ p := by
  have h : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hm
  exact ⟨_, Finset.max'_mem _ h, fun q hq ↦ Finset.le_max' _ q hq⟩

private theorem prime_dvd_succ_lt {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (ho : Odd q)
    (hd : r ∣ 1 + q) : r < q := by
  obtain ⟨k, hk⟩ := ho
  rw [show 1 + q = 2 * (k + 1) by omega, hr.dvd_mul] at hd
  have htwo := hq.two_le
  exact hd.elim (fun h ↦ by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
    (fun h ↦ by have := Nat.le_of_dvd (Nat.succ_pos k) h; omega)

private theorem sigma_below {m p : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hmax : ∀ q ∈ m.primeFactors, q ≤ p) :
    ∀ r ∈ (σ 1 m).primeFactors, r < p := by
  intro r hr
  have hd := Nat.dvd_of_mem_primeFactors hr
  rw [← isMultiplicative_sigma.prod_primeFactors hs] at hd
  obtain ⟨q, hq, hsum⟩ := ((Nat.prime_of_mem_primeFactors hr).prime.dvd_finsetProd_iff _).mp hd
  have hqprime := Nat.prime_of_mem_primeFactors hq
  rw [sigma_one_apply, hqprime.divisors] at hsum
  simp [Ne.symm hqprime.ne_one] at hsum
  exact (prime_dvd_succ_lt (Nat.prime_of_mem_primeFactors hr) hqprime
    (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)) hsum).trans_le (hmax q hq)

private theorem previous_mem {p : ℕ} (h : 2 < p) : previous p ∈ p.primesBelow := by
  simpa [previous] using Finset.sup_mem_of_nonempty (f := id)
    (show p.primesBelow.Nonempty from ⟨2, Nat.mem_primesBelow.mpr ⟨h, Nat.prime_two⟩⟩)

private theorem previous_dvd {m p : ℕ} (hp : p ∈ m.primeFactors) (hodd : p ≠ 2) :
    previous p ∣ F m := by
  have hw : previous p ∣ weight p := by simp [weight, hodd]
  exact hw.trans ((dvd_pow_self _ (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp)
    (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)).ne').trans (Finset.dvd_prod_of_mem _ hp))

private theorem smaller_weights {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : q ≤ p) :
    ¬ p ∣ weight q := by
  by_cases htwo : q = 2
  · simpa [weight, htwo] using hp.not_dvd_one
  · have hmem := previous_mem (lt_of_le_of_ne hq.two_le (Ne.symm htwo))
    simp only [weight, if_neg htwo, hp.dvd_mul, not_or]
    exact ⟨Nat.not_dvd_of_pos_of_lt (by have := hq.two_le; omega) (by have := hq.two_le; omega),
      Nat.not_dvd_of_pos_of_lt (Nat.prime_of_mem_primesBelow hmem).pos ((Nat.lt_of_mem_primesBelow hmem).trans_le h)⟩

/-- A prime of the input separates the two transformed values whenever all
prime factors of the second argument are smaller than it. -/
theorem support_obstruction {m s p : ℕ} (hp : p ∈ m.primeFactors) (hodd : p ≠ 2)
    (hs : ∀ q ∈ s.primeFactors, q < p) : ¬ F m ∣ F s := by
  have hprev := previous_mem (lt_of_le_of_ne (Nat.prime_of_mem_primeFactors hp).two_le (Ne.symm hodd))
  intro hd
  obtain ⟨q, hq, hdq⟩ := ((Nat.prime_of_mem_primesBelow hprev).prime.dvd_finsetProd_iff _).mp ((previous_dvd hp hodd).trans hd : previous p ∣ F s)
  exact smaller_weights (Nat.prime_of_mem_primesBelow hprev) (Nat.prime_of_mem_primeFactors hq)
    (Finset.le_sup (f := id) (Nat.mem_primesBelow.mpr ⟨hs q hq, Nat.prime_of_mem_primeFactors hq⟩))
    ((Nat.prime_of_mem_primesBelow hprev).dvd_of_dvd_pow hdq)

theorem squarefree_case {m : ℕ} (hm : 1 < m) (ho : Odd m) (hs : Squarefree m) :
    ¬ F m ∣ F (σ 1 m) := by
  obtain ⟨p, hp, hmax⟩ := prime_max hm
  exact support_obstruction hp (fun e ↦ (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (e ▸ Nat.dvd_of_mem_primeFactors hp))) (sigma_below ho hs hmax)

/-- The successor in the increasing prime list, on prime inputs. -/
noncomputable def nextPrime (p : ℕ) := Nat.nth Nat.Prime (p.primeCounting' + 1)

private theorem nextPrime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    nextPrime p ≠ nextPrime q := by
  intro eq
  have he := Nat.add_right_cancel ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective eq)
  exact hne ((Nat.nth_count hp).symm.trans ((congrArg (Nat.nth Nat.Prime) he).trans (Nat.nth_count hq)))

private theorem lt_nextPrime {p : ℕ} (hp : p.Prime) : p < nextPrime p := by
  exact lt_of_eq_of_lt (Nat.nth_count hp).symm
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self p.primeCounting'))

/-- Shift each prime in the factorization to the next prime (OEIS A003961). -/
noncomputable def shift (n : ℕ) := ∏ p ∈ n.primeFactors, nextPrime p ^ n.factorization p

private theorem shift_product {n : ℕ} (hs : Squarefree n) :
    shift n = ∏ p ∈ n.primeFactors, nextPrime p := by
  exact Finset.prod_congr rfl fun p h ↦ by
    simp [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h)]

private theorem shift_odd {n : ℕ} (hs : Squarefree n) : Odd (shift n) := by
  rw [shift_product hs, ← Nat.not_even_iff_odd, even_iff_two_dvd]
  apply Nat.prime_two.prime.not_dvd_finsetProd
  exact fun p _ h ↦ by
    have h₂ := ((Nat.prime_nth_prime (p.primeCounting' + 1)).dvd_iff_eq (by decide : 2 ≠ 1)).mp h
    exact (by have := Nat.add_two_le_nth_prime (p.primeCounting' + 1); omega)

private theorem shift_sqfree {n : ℕ} (hs : Squarefree n) : Squarefree (shift n) := by
  rw [shift_product hs]
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ (fun p _ ↦ (Nat.prime_nth_prime _).squarefree)
  intro p hp q hq hne
  apply Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (Nat.prime_nth_prime _) (Nat.prime_nth_prime _)).mpr ?_)
  exact nextPrime_ne (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hne

private theorem shift_gt_one {n : ℕ} (hn : 1 < n) (hs : Squarefree n) : 1 < shift n := by
  rw [shift_product hs]
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hn
  exact (Nat.prime_nth_prime (p.primeCounting' + 1)).one_lt.trans_le
    (Nat.le_of_dvd (Finset.prod_pos fun q _ ↦ (Nat.prime_nth_prime _).pos)
      (Finset.dvd_prod_of_mem nextPrime hp))

/-- Karttunen's divisibility conjecture at every squarefree original input n > 1. -/
theorem A353794_squarefree {n : ℕ} (hn : 1 < n) (hs : Squarefree n) :
    ¬ F (shift n) ∣ F (σ 1 (shift n)) := by
  exact squarefree_case (shift_gt_one hn hs) (shift_odd hs) (shift_sqfree hs)

def Exception (n : ℕ) : Prop := 1 < n ∧ F (shift n) ∣ F (σ 1 (shift n))

private theorem shift_contains {n q : ℕ} (hq : q ∈ n.primeFactors) :
    nextPrime q ∈ (shift n).primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨Nat.prime_nth_prime _, ?_, ?_⟩
  · exact (dvd_pow_self _ ((Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd (Nat.mem_primeFactors.mp hq).2.2
      (Nat.dvd_of_mem_primeFactors hq)).ne').trans (Finset.dvd_prod_of_mem _ hq)
  · exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ pow_ne_zero _ (Nat.prime_nth_prime _).ne_zero

private theorem sigma_shift (n : ℕ) : σ 1 (shift n) =
    ∏ q ∈ n.primeFactors, σ 1 (nextPrime q ^ n.factorization q) := by
  apply isMultiplicative_sigma.map_prod
  exact fun p hp q hq hne ↦ Nat.coprime_pow_primes _ _ (Nat.prime_nth_prime _) (Nat.prime_nth_prime _)
    (nextPrime_ne (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hne)

/-- If all the repeated prime powers contribute small divisor sums, a larger
shifted prime of the same input rules out the divisibility. -/
theorem repeated_prime_bound {n C : ℕ} (h : Exception n)
    (hsmall : ∀ q ∈ n.primeFactors, 2 ≤ n.factorization q →
      σ 1 (nextPrime q ^ n.factorization q) ≤ C) : ∀ q ∈ n.primeFactors, q ≤ C := by
  intro t ht
  by_contra! hbig
  have hnon : (shift n).primeFactors.Nonempty := ⟨_, shift_contains ht⟩
  obtain ⟨P, hP, hmax⟩ := prime_max (Nat.nonempty_primeFactors.mp hnon)
  have htP := (lt_nextPrime (Nat.prime_of_mem_primeFactors ht)).trans_le (hmax _ (shift_contains ht))
  apply support_obstruction hP (by have := (Nat.prime_of_mem_primeFactors ht).two_le; omega) ?_ h.2
  intro r hr
  have hd := Nat.dvd_of_mem_primeFactors hr
  rw [sigma_shift] at hd
  obtain ⟨q, hq, hdiv⟩ := ((Nat.prime_of_mem_primeFactors hr).prime.dvd_finsetProd_iff _).mp hd
  have hqprime : (nextPrime q).Prime := Nat.prime_nth_prime _
  by_cases he : 2 ≤ n.factorization q
  · exact ((Nat.le_of_dvd (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hqprime.ne_zero)) hdiv).trans (hsmall q hq he)).trans_lt (hbig.trans htP)
  · have hone : n.factorization q = 1 := by
      have := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd (Nat.mem_primeFactors.mp hq).2.2 (Nat.dvd_of_mem_primeFactors hq)
      omega
    simp [hone, sigma_one_apply, hqprime.divisors, Ne.symm hqprime.ne_one] at hdiv
    exact (prime_dvd_succ_lt (Nat.prime_of_mem_primeFactors hr) hqprime
      (hqprime.odd_of_ne_two (by have := lt_nextPrime (Nat.prime_of_mem_primeFactors hq); have := (Nat.prime_of_mem_primeFactors hq).two_le; omega)) hdiv).trans_le (hmax _ (shift_contains hq))

private theorem exponent_bound {n K q : ℕ} (hq : q ∈ n.primeFactors)
    (hb : ∀ d : ℕ, d ^ 2 ∣ n → d ≤ K) : n.factorization q ≤ 2 * K + 1 := by
  have hd : (q ^ (n.factorization q / 2)) ^ 2 ∣ n := by
    rw [← pow_mul, (Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization (Nat.mem_primeFactors.mp hq).2.2]
    omega
  have hh : n.factorization q / 2 < q ^ (n.factorization q / 2) := Nat.lt_pow_self (Nat.prime_of_mem_primeFactors hq).one_lt
  have := hb _ hd
  omega

private theorem smooth_bound {n C E : ℕ} (hn : n ≠ 0)
    (hc : ∀ q ∈ n.primeFactors, q ≤ C) (he : ∀ q ∈ n.primeFactors, n.factorization q ≤ E) :
    n ≤ C.factorial ^ E := by
  apply Nat.le_of_dvd (pow_pos (Nat.factorial_pos _) _)
  apply (Nat.factorization_le_iff_dvd hn (pow_ne_zero _ (Nat.factorial_ne_zero _))).mp
  intro q
  by_cases hq : q ∈ n.primeFactors
  · exact (he q hq).trans (((Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization
      (pow_ne_zero _ (Nat.factorial_ne_zero _))).mp
      (pow_dvd_pow_of_dvd (Nat.dvd_factorial (Nat.prime_of_mem_primeFactors hq).pos (hc q hq)) E))
  · simp [(Finsupp.notMem_support_iff.mp hq : n.factorization q = 0)]

theorem large_square_divisor (K : ℕ) : ∃ B : ℕ, ∀ n > B, Exception n →
    ∃ d > K, d ^ 2 ∣ n := by
  let C := (Finset.range (K + 1)).sup fun q ↦ (Finset.range (2 * K + 2)).sup fun e ↦ σ 1 (nextPrime q ^ e)
  refine ⟨C.factorial ^ (2*K+1), ?_⟩
  intro n hn hex
  by_contra! hnotsq
  have hb : ∀ d : ℕ, d ^ 2 ∣ n → d ≤ K := fun d hd ↦ le_of_not_gt fun hl ↦ hnotsq d hl hd
  apply hn.not_ge (smooth_bound (by have := hex.1; omega) (repeated_prime_bound hex ?_) (fun _ h ↦ exponent_bound h hb))
  intro q hq hpow
  have hqK := hb q (((Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization (Nat.mem_primeFactors.mp hq).2.2).mpr hpow)
  exact (Finset.le_sup (f := fun e ↦ σ 1 (nextPrime q ^ e)) (Finset.mem_range.mpr (Nat.lt_succ_of_le (exponent_bound hq hb)))).trans
    (Finset.le_sup (f := fun q ↦ (Finset.range (2*K+2)).sup fun e ↦ σ 1 (nextPrime q ^ e)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hqK)))

/-- Number of exceptional positive indices at most X. -/
noncomputable def exceptionCount (X : ℕ) : ℕ := by
  classical
  exact ((Finset.Ioc 0 X).filter Exception).card

private theorem counting_cover {B K : ℕ}
    (hc : ∀ n > B, Exception n → ∃ d > K, d ^ 2 ∣ n) (X : ℕ) :
    exceptionCount X ≤ B + ∑ i ∈ Finset.range X, X / (K + i + 1) ^ 2 := by
  classical
  let multiples := fun i : ℕ ↦ (Finset.Ioc 0 X).filter fun n ↦ (K + i + 1)^2 ∣ n
  have cover : ((Finset.Ioc 0 X).filter Exception) ⊆
      Finset.Ioc 0 B ∪ (Finset.range X).biUnion multiples := by
    intro n hn
    obtain ⟨hi, he⟩ := Finset.mem_filter.mp hn
    rcases le_or_gt n B with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hi).1, h⟩)
    · obtain ⟨d, hd, hdvd⟩ := hc n h he
      have hdX := (Nat.le_of_dvd (Finset.mem_Ioc.mp hi).1 hdvd).trans (Finset.mem_Ioc.mp hi).2
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d - (K+1), Finset.mem_range.mpr ?_, ?_⟩)
      · have : d ≤ d ^ 2 := Nat.le_self_pow (by decide) d
        omega
      · exact Finset.mem_filter.mpr ⟨hi, by simpa only [show K + (d - (K+1)) + 1 = d by omega] using hdvd⟩
  apply (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans ?_)
  simpa [multiples, Nat.Ioc_filter_dvd_card_eq_div] using
    (add_le_add_right (Finset.card_biUnion_le (s := Finset.range X) (t := multiples)) B)

private theorem reciprocal_bound (K m : ℕ) (hK : 0 < K) :
    (∑ i ∈ Finset.range m, 1 / ((K + i + 1 : ℕ) : ℝ) ^ 2) ≤
      1 / (K : ℝ) - 1 / ((K + m : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc K m 1]
    have hx : (0 : ℝ) < (K + m : ℕ) := by exact_mod_cast (show 0 < K + m by omega)
    have step (x : ℝ) (hx : 0 < x) : 1 / (x+1)^2 ≤ 1/x - 1/(x+1) := by
      field_simp
      nlinarith
    simp only [Nat.cast_succ] at *
    linarith only [ih, step _ hx]

theorem count_bound {K : ℕ} (hK : 0 < K) : ∃ B : ℕ, ∀ X : ℕ,
    (exceptionCount X : ℝ) ≤ B + (X : ℝ) / K := by
  obtain ⟨B, hb⟩ := large_square_divisor K
  refine ⟨B, fun X ↦ ?_⟩
  have hcast : (exceptionCount X : ℝ) ≤ (B : ℝ) + ∑ i ∈ Finset.range X, ((X / (K + i + 1)^2 : ℕ) : ℝ) := by exact_mod_cast counting_cover hb X
  apply hcast.trans (add_le_add_right ?_ (B : ℝ))
  calc
    _ ≤ ∑ i ∈ Finset.range X, (X : ℝ) * (1 / ((K + i + 1 : ℕ) : ℝ)^2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self X ((K + i + 1)^2)
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      rw [← mul_one_div (X : ℝ) (K : ℝ)]
      exact mul_le_mul_of_nonneg_left ((reciprocal_bound K X hK).trans (sub_le_self _ (by positivity))) (by positivity)

/-- The set of counterexamples to the exact conjecture has natural density zero. -/
theorem density_zero : Filter.Tendsto (fun X : ℕ ↦ (exceptionCount X : ℝ) / X)
    Filter.atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  have hKpos : (0 : ℝ) < K := (by positivity : (0 : ℝ) < 2 / ε).trans hK
  obtain ⟨B, hB⟩ := count_bound (K := K) (by exact_mod_cast hKpos)
  refine ⟨(B + 1) * K, fun X hX ↦ ?_⟩
  have hXr : ((B : ℝ) + 1) * K ≤ X := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < X := (by positivity : (0 : ℝ) < (B + 1 : ℝ) * K).trans_le hXr
  rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity), div_lt_iff₀ hXpos]
  have hBX := (le_div_iff₀ hKpos).mpr hXr
  have hsmall : 2 / (K : ℝ) < ε := (div_lt_iff₀ hKpos).mpr (by linarith [(div_lt_iff₀ hε).mp hK])
  exact lt_of_le_of_lt (by linarith only [hB X, hBX] : (exceptionCount X : ℝ) ≤ 2 * (X / (K : ℝ)))
    (by simpa only [div_mul_eq_mul_div, mul_div_assoc] using mul_lt_mul_of_pos_right hsmall hXpos)

end PrimeSupport
