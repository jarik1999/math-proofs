import PrimeSupport

/-!
# Divisibility and abundancy for OEIS A353794

The rational weight recovers an odd input after squaring. `TwoPrimeFactors`
proves the sharp-gap application with a small congruence argument. `QuotientSpectrum`
classifies every ratio below three. `ThreePrimeCheck` uses this classification and
a kernel-checked interval argument for unrestricted prime exponents.
-/

namespace PrimeSupport

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

noncomputable section

/-- Extend prime weights completely multiplicatively to positive integers. -/
private def extend {R : Type*} [CommMonoidWithZero R] (w : ℕ → R) : ℕ →*₀ R where
  toFun n := if n = 0 then 0 else n.factorization.prod (fun p e ↦ w p ^ e)
  map_zero' := by simp
  map_one' := by simp
  map_mul' a b := by
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
      simp [ha, hb, Nat.factorization_mul, Finsupp.prod_add_index', pow_add]

private theorem extend_prime {R : Type*} [CommMonoidWithZero R] (w : ℕ → R)
    {p : ℕ} (hp : p.Prime) : extend w p = w p := by
  simp [extend, hp.ne_zero, hp.factorization]

/-- The rational prime weights used to invert F after squaring. The guard makes
the recursion total. Only the values below r occur in its factor product. -/
private def primeMass (r : ℕ) : ℚ :=
  if r.Prime ∧ 2 < r then
    let p := nextPrime r
    (p : ℚ)^2 / (3 * extend (fun q ↦ if _h : q < r then primeMass q else 1) ((p-1)/2))
  else 3
termination_by r

/-- A completely multiplicative function with mass (F n) = n² on odd n. -/
def mass : ℕ →*₀ ℚ := extend primeMass

private theorem successor_spec {r : ℕ} (hr : r.Prime) :
    r < nextPrime r ∧ nextPrime r ≤ 2*r ∧
    ∀ q : ℕ, q.Prime → r < q → nextPrime r ≤ q := by
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have least (q : ℕ) (hq : q.Prime) (hl : r < q) : nextPrime r ≤ q :=
    (mono.monotone (Nat.count_strict_mono hr hl)).trans_eq (Nat.nth_count hq)
  obtain ⟨q, hq, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul r hr.ne_zero
  exact ⟨(Nat.nth_count hr).symm.trans_lt (mono (Nat.lt_succ_self r.primeCounting')),
    (least q hq hl).trans hu, least⟩

private theorem odd_successor {r : ℕ} (hr : r.Prime) :
    nextPrime r = 2 * ((nextPrime r - 1)/2) + 1 := by
  obtain ⟨k, hk⟩ := (Nat.prime_nth_prime (r.primeCounting' + 1)).odd_of_ne_two
    (show nextPrime r ≠ 2 from ne_of_gt (hr.two_le.trans_lt (successor_spec hr).1))
  change nextPrime r = 2*k+1 at hk
  omega

private theorem mass_two : mass 2 = 3 := by
  rw [mass, extend_prime _ Nat.prime_two, primeMass]
  simp

private theorem mass_prime_rule {r : ℕ} (hr : r.Prime) (h : 2 < r) :
    mass r = (nextPrime r : ℚ)^2 / (3 * mass ((nextPrime r - 1)/2)) := by
  let t := (nextPrime r - 1) / 2
  have ht : t < r := by dsimp [t]; have := (successor_spec hr).2.1; omega
  have htpos : t ≠ 0 := by dsimp [t]; have := (successor_spec hr).1; omega
  rw [mass, extend_prime _ hr, primeMass, if_pos ⟨hr,h⟩]
  change _ / (3 * extend (fun q ↦ if _h : q < r then primeMass q else 1) t) =
    _ / (3 * extend primeMass t)
  congr 2
  simp only [extend, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, if_neg htpos, Nat.prod_factorization_eq_prod_primeFactors]
  exact Finset.prod_congr rfl fun q hq ↦ by simp [(Nat.le_of_mem_primeFactors hq).trans_lt ht]

private def Bounds (n : ℕ) : Prop :=
  25 ≤ 9 * mass n ∧ 4 * mass n ≤ 3 * (n : ℚ)^2 ∧
  (3 ≤ n → 16 * mass n ≤ 9 * (n : ℚ)^2) ∧
  (3 ≤ n → n ≠ 4 → 25 * mass n ≤ 12 * (n : ℚ)^2)

private theorem sharp_bounds {n : ℕ} (hl : 25 ≤ 9 * mass n)
    (hu : 25 * mass n ≤ 12 * (n : ℚ)^2) : Bounds n := by
  exact ⟨hl, by nlinarith [sq_nonneg (n : ℚ)], fun _ ↦ by nlinarith [sq_nonneg (n : ℚ)],
    fun _ _ ↦ hu⟩

private theorem bounds_prime {r : ℕ} (hr : r.Prime) (h : 2 < r)
    (ih : ∀ t < r, 2 ≤ t → Bounds t) : Bounds r := by
  let p := nextPrime r
  let t := (p - 1) / 2
  have hs := successor_spec hr
  have htEq : p = 2*t + 1 := odd_successor hr
  have htr : t < r := by change nextPrime r = 2*t+1 at htEq; omega
  have ht2 : 2 ≤ t := by have := hs.1; change nextPrime r = 2*t+1 at htEq; omega
  obtain ⟨hlo, _, _, hupper⟩ := ih t htr ht2
  have hpos : 0 < 3 * mass t := by linarith
  have hpr : (p : ℚ) ≤ 2*(r : ℚ) := by exact_mod_cast hs.2.1
  have hpt : (p : ℚ) = 2*(t : ℚ)+1 := by exact_mod_cast htEq
  apply sharp_bounds
  all_goals rw [mass_prime_rule hr h, ← mul_div_assoc]
  rw [le_div_iff₀ hpos]
  change 25 * (3 * mass t) ≤ 9 * (p : ℚ)^2
  by_cases htwo : t = 2
  · norm_num [htEq, htwo, mass_two]
  · have h4 : t ≠ 4 := by
      intro eq
      exact (by decide : ¬ Nat.Prime 9) ((show p = 9 by omega) ▸ (Nat.prime_nth_prime _ : p.Prime))
    rw [hpt]; nlinarith [hupper (by omega) h4, (show (0:ℚ) ≤ t by positivity)]
  rw [div_le_iff₀ hpos]
  change 25 * (p : ℚ)^2 ≤ 12 * (r : ℚ)^2 * (3 * mass t)
  nlinarith only [mul_nonneg (sq_nonneg (r : ℚ)) (sub_nonneg.mpr hlo),
    pow_le_pow_left₀ (by positivity : (0 : ℚ) ≤ p) hpr 2]

private theorem bounds_composite {a b : ℕ} (ha2 : 2 ≤ a) (hb2 : 2 ≤ b)
    (ha : Bounds a) (hb : Bounds b) : Bounds (a*b) := by
  wlog hab : a ≤ b generalizing a b
  · simpa [Nat.mul_comm] using this hb2 ha2 hb ha (by omega)
  obtain ⟨la, ua, _, _⟩ := ha
  obtain ⟨lb, ub, ub3, _⟩ := hb
  have hprod := mul_le_mul ua ub (by linarith : 0 ≤ 4 * mass b) (by positivity)
  have hsquare := sq_nonneg ((a : ℚ) * b)
  unfold Bounds
  rw [map_mul, Nat.cast_mul]
  refine ⟨?_, ?_, fun _ ↦ ?_, fun _ hfour ↦ ?_⟩
  · nlinarith only [mul_nonneg (sub_nonneg.mpr la) (sub_nonneg.mpr lb), la, lb]
  · nlinarith only [hprod, hsquare]
  · nlinarith only [hprod]
  have hb3 : 3 ≤ b := by
    by_contra! h
    interval_cases b
    interval_cases a
    contradiction
  nlinarith only [hsquare, mul_le_mul ua (ub3 hb3) (by linarith : 0 ≤ 16 * mass b) (by positivity)]

private theorem mass_bounds (n : ℕ) (hn : 2 ≤ n) : Bounds n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_lt_of_le hn with he | hgt
    · subst n; norm_num [Bounds, mass_two]
    by_cases hp : n.Prime
    · exact bounds_prime hp hgt ih
    obtain ⟨a, b, ha, hb, he⟩ := (Nat.not_prime_iff_exists_mul_eq hn).mp hp
    have ha2 : 2 ≤ a := by by_contra! h; interval_cases a <;> simp_all
    have hb2 : 2 ≤ b := by by_contra! h; interval_cases b <;> simp_all
    exact he ▸ bounds_composite ha2 hb2 (ih a ha ha2) (ih b hb hb2)

private theorem previous_spec {p : ℕ} (hp : p.Prime) (h : 2 < p) :
    (previous p).Prime ∧ previous p < p ∧ nextPrime (previous p) = p := by
  have hmem : previous p ∈ p.primesBelow := by
    simpa [previous] using Finset.sup_mem_of_nonempty (f := id)
      (show p.primesBelow.Nonempty from ⟨2, Nat.mem_primesBelow.mpr ⟨h, Nat.prime_two⟩⟩)
  obtain ⟨hrlt, hr⟩ := Nat.mem_primesBelow.mp hmem
  refine ⟨hr, hrlt, le_antisymm ((successor_spec hr).2.2 _ hp hrlt) ?_⟩
  by_contra! hlt
  have hq : nextPrime (previous p) ∈ p.primesBelow := Nat.mem_primesBelow.mpr ⟨hlt, Nat.prime_nth_prime _⟩
  exact (successor_spec hr).1.not_ge (Finset.le_sup (f := id) hq)

private theorem mass_weight {p : ℕ} (hp : p.Prime) (h : 2 < p) :
    mass (weight p) = (p : ℚ)^2 := by
  obtain ⟨hr, hrp, hn⟩ := previous_spec hp h
  rw [weight, if_neg (by omega), map_mul]
  rcases eq_or_lt_of_le hr.two_le with he | hodd
  · have hp3 := (successor_spec Nat.prime_two).2.2 3 Nat.prime_three (by decide)
    have h3 : p = 3 := by rw [← he] at hn; omega
    rw [← he, h3, show 3-1 = 2 by decide, mass_two]
    norm_num
  let t := (p-1)/2
  have ht : p = 2*t+1 := by simpa [hn, t] using odd_successor hr
  have htwo : 2 ≤ t := by omega
  have htpos : 0 < mass t := by linarith [(mass_bounds t htwo).1]
  have hmass : mass (previous p) = (p : ℚ)^2 / (3 * mass t) := by simpa [hn, t] using mass_prime_rule hr hodd
  rw [hmass, show p - 1 = 2*t by omega, map_mul, mass_two]
  field_simp

private theorem F_eq {n : ℕ} (hn : n ≠ 0) : F n = extend weight n := by
  simp [F, extend, hn, Nat.prod_factorization_eq_prod_primeFactors]

private theorem inverse_odd (n : ℕ) : Odd n → mass (extend weight n) = (n : ℚ)^2 := by
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime p hp =>
    intro h
    rw [extend_prime _ hp]
    exact mass_weight hp (lt_of_le_of_ne hp.two_le (fun he ↦ (show ¬ Odd (2 : ℕ) by decide) (he ▸ h)))
  | mul a b ha hb =>
    intro h
    simp only [map_mul, Nat.cast_mul, mul_pow, ha (h.of_dvd_nat (dvd_mul_right a b)),
      hb (h.of_dvd_nat (dvd_mul_left b a))]

/-- On positive odd inputs the multiplicative weight recovers the square of the input. -/
theorem mass_F {n : ℕ} (hn : Odd n) : mass (F n) = (n : ℚ)^2 := by
  rw [F_eq (by obtain ⟨k,h⟩ := hn; omega)]
  exact inverse_odd n hn

/-- Divisibility between the transformed values of odd integers forces equality
of the inputs or a gap of at least five thirds between them. -/
theorem divisibility_gap {a b : ℕ} (ha : Odd a) (hb : Odd b) (hd : F a ∣ F b) :
    a = b ∨ 5*a ≤ 3*b := by
  obtain ⟨k, hk⟩ := hd
  have hm := congrArg (fun n ↦ mass n) hk
  simp only [map_mul, mass_F ha, mass_F hb] at hm
  have hbpos : 0 < b := by obtain ⟨j,h⟩ := hb; omega
  rcases k with _ | _ | k
  · simp at hm; omega
  · change (b : ℚ)^2 = (a : ℚ)^2 * mass 1 at hm
    simp only [map_one, mul_one] at hm
    exact Or.inl (by exact_mod_cast (sq_eq_sq₀ (by positivity) (by positivity)).mp hm.symm)
  have hlow := (mass_bounds (k+2) (by omega)).1
  have hineq := mul_le_mul_of_nonneg_left hlow (sq_nonneg (a : ℚ))
  have hs : (5 * (a : ℚ))^2 ≤ (3 * (b : ℚ))^2 := by nlinarith only [hm, hineq]
  exact Or.inr (by exact_mod_cast (sq_le_sq₀ (by positivity) (by positivity)).mp hs)

/-- The ratio 5/3 in the divisibility gap is attained. -/
theorem gap_attained : F 3 = 4 ∧ F 5 = 12 := by
  rw [F_eq (by decide : 3 ≠ 0), F_eq (by decide : 5 ≠ 0), extend_prime _ Nat.prime_three,
    extend_prime _ (by decide : Nat.Prime 5)]
  decide

private theorem remove_twos (e : ℕ) {b : ℕ} (hb : b ≠ 0) : F (2^e * b) = F b := by
  rw [F_eq (mul_ne_zero (by positivity) hb), F_eq hb, map_mul, map_pow,
    extend_prime _ Nat.prime_two]
  simp [weight]

private theorem odd_ne_zero {n : ℕ} (hn : Odd n) : n ≠ 0 := by
  obtain ⟨k, hk⟩ := hn
  omega

/-- Write the divisor sum as a power of two times an odd number b. An exceptional
shifted input m either divides its divisor sum with power-of-two ratio or has b/m ≥ 5/3. -/
theorem sigma_gap {m : ℕ} (hm : Odd m) (hd : F m ∣ F (σ 1 m)) :
    ∃ e b : ℕ, Odd b ∧ σ 1 m = 2^e * b ∧ (m = b ∨ 5*m ≤ 3*b) := by
  obtain ⟨e, b, hb, heq⟩ := Nat.exists_eq_two_pow_mul_odd
    (ArithmeticFunction.sigma_pos 1 m (odd_ne_zero hm)).ne'
  rw [heq, remove_twos e (odd_ne_zero hb)] at hd
  exact ⟨e, b, hb, heq, divisibility_gap hm hb hd⟩

private theorem lt_sigma {m : ℕ} (hm : 1 < m) : m < σ 1 m := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have h : 1 ≤ ∑ i ∈ m.properDivisors, i := Finset.single_le_sum
    (f := id) (fun i _ ↦ Nat.zero_le i) (Nat.one_mem_properDivisors_iff_one_lt.mpr hm)
  omega

/-- All odd shifted inputs of abundancy below 5/3 satisfy the conjecture. -/
theorem low_abundancy {m : ℕ} (hm : 1 < m) (ho : Odd m) (h : 3 * σ 1 m < 5*m) :
    ¬ F m ∣ F (σ 1 m) := by
  intro hd
  obtain ⟨e, b, _, he, hgap⟩ := sigma_gap ho hd
  have hlt := lt_sigma hm
  have hb : b ≤ σ 1 m := Nat.le_of_dvd (ArithmeticFunction.sigma_pos 1 m (by omega)) ⟨2^e, by simpa [Nat.mul_comm] using he⟩
  rcases hgap with rfl | hlarge
  · rcases e with _ | k
    · simp at he; omega
    · have h2 : 2 ≤ 2^(k+1) := by rw [pow_succ]; have := Nat.two_pow_pos k; omega
      have := Nat.mul_le_mul_right m h2
      omega
  · omega

/-- The ordinary abundancy index, sigma(n)/n. -/
def abundancy (n : ℕ) : ℚ := (σ 1 n : ℕ) / (n : ℚ)

private theorem abundancy_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    abundancy (p^e) < (p : ℚ) / (p-1) := by
  have hg := geom_sum_mul_add (p-1) (e+1)
  rw [Nat.sub_add_cancel hp.one_le, ← sigma_one_apply_prime_pow hp, pow_succ] at hg
  have hq : ((σ 1 (p^e) : ℕ) : ℚ) * ((p : ℚ)-1) < (p : ℚ)^e * p := by
    have hc : ((p-1 : ℕ) : ℚ) = (p : ℚ)-1 := by rw [Nat.cast_sub hp.one_le]; norm_num
    rw [← hc]
    exact_mod_cast (show σ 1 (p^e) * (p - 1) < p^e * p by omega)
  unfold abundancy
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  rw [div_lt_div_iff₀ (by exact_mod_cast pow_pos hp.pos e) (sub_pos.mpr hpq)]
  simpa [Nat.cast_pow, mul_comm] using hq

private theorem low_index {m : ℕ} (hm : 1 < m) (ho : Odd m)
    (hl : abundancy m < 5/3) : ¬ F m ∣ F (σ 1 m) := by
  apply low_abundancy hm ho
  rw [abundancy, div_lt_div_iff₀ (by exact_mod_cast (show 0 < m by omega)) (by norm_num)] at hl
  exact_mod_cast (by linarith only [hl] : 3*((σ 1 m : ℕ) : ℚ) < 5*m)

private theorem upper_factor {p : ℕ} {c : ℚ} (hp : 1 < p) (h : (p : ℚ) ≤ c * (p-1)) :
    (p : ℚ)/(p-1) ≤ c := by
  exact (div_le_iff₀ (sub_pos.mpr (by exact_mod_cast hp))).mpr h

theorem prime_power_case {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : 0 < e) :
    ¬ F (p^e) ∣ F (σ 1 (p^e)) := by
  apply low_index (one_lt_pow' hp.one_lt he.ne') ho.pow
  apply (abundancy_prime_pow hp e).trans_le (upper_factor hp.one_lt ?_)
  have h3 : 3 ≤ p := by obtain ⟨k,hk⟩ := ho; have := hp.two_le; omega
  linarith [show (3 : ℚ) ≤ p by exact_mod_cast h3]

private theorem shift_eq {n : ℕ} (hn : n ≠ 0) : shift n = extend nextPrime n := by
  simp [shift, extend, hn, Nat.prod_factorization_eq_prod_primeFactors]

/-- Karttunen's exact nondivisibility at every prime-power original index. -/
theorem A353794_prime_power {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    ¬ F (shift (p^e)) ∣ F (σ 1 (shift (p^e))) := by
  rw [shift_eq (pow_ne_zero _ hp.ne_zero), map_pow, extend_prime _ hp]
  exact prime_power_case (Nat.prime_nth_prime _)
    ((Nat.prime_nth_prime _).odd_of_ne_two
      (show nextPrime p ≠ 2 from ne_of_gt (hp.two_le.trans_lt (successor_spec hp).1))) he

section TwoPrimeFactors

private theorem consecutive {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hl : r < p)
    (h : ∀ j, r < j → j < p → ¬ Nat.Prime j) : nextPrime r = p := by
  exact le_antisymm ((successor_spec hr).2.2 p hp hl)
    (le_of_not_gt fun hj ↦ h _ (successor_spec hr).1 hj (Nat.prime_nth_prime _))

private theorem small_masses :
    mass 3 = 25/9 ∧ mass 5 = 147/25 ∧ mass 7 = 3025/441 ∧
    mass 11 = 169/25 ∧ mass 13 = 289/81 := by
  have n3 : nextPrime 3 = 5 := consecutive (by decide) (by decide) (by decide)
    (by intro j hl hu; interval_cases j ; decide)
  have n5 : nextPrime 5 = 7 := consecutive (by decide) (by decide) (by decide)
    (by intro j hl hu; interval_cases j ; decide)
  have n7 : nextPrime 7 = 11 := consecutive (by decide) (by decide) (by decide)
    (by intro j hl hu; interval_cases j <;> decide)
  have n11 : nextPrime 11 = 13 := consecutive (by decide) (by decide) (by decide)
    (by intro j hl hu; interval_cases j ; decide)
  have n13 : nextPrime 13 = 17 := consecutive (by decide) (by decide) (by decide)
    (by intro j hl hu; interval_cases j <;> decide)
  have h3 : mass 3 = 25/9 := by
    rw [mass_prime_rule (by decide : Nat.Prime 3) (by decide), n3]
    norm_num [mass_two]
  have h5 : mass 5 = 147/25 := by
    rw [mass_prime_rule (by decide : Nat.Prime 5) (by decide), n5]
    norm_num [h3]
  have h7 : mass 7 = 3025/441 := by
    rw [mass_prime_rule (by decide : Nat.Prime 7) (by decide), n7]
    norm_num [h5]
  have h11 : mass 11 = 169/25 := by
    rw [mass_prime_rule (by decide : Nat.Prime 11) (by decide), n11]
    change (13:ℚ)^2 / (3 * mass (2*3)) = _
    rw [map_mul, mass_two, h3]
    norm_num
  have h13 : mass 13 = 289/81 := by
    rw [mass_prime_rule (by decide : Nat.Prime 13) (by decide), n13]
    change (17:ℚ)^2 / (3 * mass (2^3)) = _
    rw [map_pow, mass_two]
    norm_num
  exact ⟨h3, h5, h7, h11, h13⟩

private theorem largest_prime_weight {s k M : ℕ} (hk : k.Prime)
    (he : F s = M*k) (hmax : ∀ r, Nat.Prime r → r ∣ M → r ≤ k) :
    nextPrime k - 1 ∣ M := by
  have hd : k ∣ F s := he ▸ dvd_mul_left k M
  obtain ⟨z, hz, hpwr⟩ := (hk.prime.dvd_finsetProd_iff _).mp hd
  have hzk := hk.dvd_of_dvd_pow hpwr
  have hz2 : z ≠ 2 := by rintro rfl; exact hk.ne_one (by simpa [weight] using hzk)
  have hzp := Nat.prime_of_mem_primeFactors hz
  obtain ⟨hr, hrz, hnext⟩ := previous_spec hzp (lt_of_le_of_ne hzp.two_le (Ne.symm hz2))
  have hw : weight z ∣ F s := (dvd_pow_self _ (Nat.Prime.factorization_pos_of_dvd hzp
    (Nat.mem_primeFactors.mp hz).2.2 (Nat.dvd_of_mem_primeFactors hz)).ne').trans (Finset.dvd_prod_of_mem _ hz)
  rw [weight, if_neg hz2] at hw hzk
  have hrd : previous z ∣ M*k := he ▸ ((dvd_mul_left _ _).trans hw)
  have hru := (hr.dvd_mul.mp hrd).elim (hmax _ hr) (Nat.le_of_dvd hk.pos)
  have hkr : k ≤ previous z := by
    rcases hk.dvd_mul.mp hzk with h | h
    · exact Finset.le_sup (f := id) (Nat.mem_primesBelow.mpr ⟨by have := Nat.le_of_dvd (by have := hzp.two_le; omega : 0 < z-1) h; omega, hk⟩)
    · exact Nat.le_of_dvd hr.pos h
  have hrk := le_antisymm hru hkr
  rw [hrk] at hnext hw
  rw [he] at hw
  rw [hnext]
  exact Nat.dvd_of_mul_dvd_mul_right hk.pos hw

private theorem mass_le_sq (u : ℕ) : mass u ≤ (u : ℚ)^2 := by
  rcases u with _ | _ | u
  · simp
  · simp
  exact (by nlinarith only [(mass_bounds (u+2) (by omega)).2.1, sq_nonneg ((u+2 : ℕ) : ℚ)])

private theorem smooth_mass {t : ℕ} (ht : 9 ≤ t)
    (hs : ∀ r, Nat.Prime r → r ∣ t → r ≤ 5) : 3 * mass t ≤ (t : ℚ)^2 := by
  have lift (d : ℕ) (hd : d ∣ t) (h : 3 * mass d ≤ (d : ℚ)^2) : 3 * mass t ≤ (t : ℚ)^2 := by
    obtain ⟨u, rfl⟩ := hd
    rw [map_mul, Nat.cast_mul, mul_pow, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mass_le_sq u) (by rcases d with _ | _ | d <;> first | solve | norm_num | linarith [(mass_bounds (d+2) (by omega)).1])).trans
      (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  obtain ⟨j, hj⟩ | ⟨r, hr, hd, ho⟩ := Nat.eq_two_pow_or_exists_odd_prime_and_dvd t
  · have hj4 : 4 ≤ j := by by_contra! hc; interval_cases j <;> omega
    apply lift 16 (hj ▸ pow_dvd_pow 2 hj4)
    change 3 * mass (2^4) ≤ (16 : ℚ)^2
    rw [map_pow, mass_two]
    norm_num
  have h5 := hs _ hr hd
  have h2 := hr.two_le
  have hcases : r = 3 ∨ r = 5 := by obtain ⟨a, ha⟩ := ho; omega
  rcases hcases with rfl | rfl
  · exact lift 3 hd (by norm_num [small_masses.1])
  · exact lift 5 hd (by norm_num [small_masses.2.1])

private theorem small_quotient {s m : ℕ} (hm : Odd m) (hs : Odd s) (hlt : m < s)
    (hu : 8*s < 15*m) (hsm : ∀ r, Nat.Prime r → r ∣ F m → r ≤ 5)
    (hd : F m ∣ F s) : 3*s = 5*m := by
  obtain ⟨k, he⟩ := hd
  have heq := congrArg (fun v ↦ mass v) he
  simp only [map_mul, mass_F hm, mass_F hs] at heq
  let x : ℚ := (s:ℚ)/m
  have hmpos : (0:ℚ) < m := by exact_mod_cast Nat.pos_of_ne_zero (odd_ne_zero hm)
  have hx : x^2 = mass k := by dsimp [x]; rw [div_pow, div_eq_iff (by positivity)]; linarith only [heq]
  have hx1 : 1 < x := (one_lt_div hmpos).mpr (by exact_mod_cast hlt)
  have hx2 : x < 15/8 := (div_lt_iff₀ hmpos).mpr (by linarith only [show (8:ℚ)*s < 15*m by exact_mod_cast hu])
  have hlow : 1 < mass k := by nlinarith only [hx, hx1, sq_nonneg (x-1)]
  have hhigh : mass k < 225/64 := by nlinarith only [hx, mul_pos (sub_pos.mpr hx2) (by linarith only [hx1] : 0 < 15/8+x)]
  have hk2 : 2 ≤ k := by by_contra! h; interval_cases k <;> norm_num at hlow
  have hk : k.Prime := by
    by_contra h
    obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq hk2).mp h
    have h2 (a b : ℕ) (ha : a < a*b) (hb : b < a*b) : 2 ≤ a := by by_contra! hc; interval_cases a <;> simp_all
    subst k
    rw [map_mul] at hhigh
    have la := (mass_bounds a (h2 a b ha hb)).1
    have lb := (mass_bounds b (h2 b a (by simpa [mul_comm] using hb) (by simpa [mul_comm] using ha))).1
    nlinarith only [hhigh, la, lb, mul_nonneg (sub_nonneg.mpr la) (sub_nonneg.mpr lb)]
  have h17 : k < 17 := by
    by_contra! hlarge
    have hdiv := largest_prime_weight hk he (fun r hr h ↦ (hsm r hr h).trans (by omega))
    let t := (nextPrime k - 1)/2
    have hP : nextPrime k = 2*t+1 := odd_successor hk
    have ht : 9 ≤ t := by have := (successor_spec hk).1; omega
    have hdt : t ∣ F m := (show t ∣ nextPrime k - 1 by exact ⟨2, by omega⟩).trans hdiv
    have hupp := smooth_mass ht (fun r hr hd ↦ hsm r hr (hd.trans hdt))
    have hpos : 0 < 3*mass t := by linarith [(mass_bounds t (by omega)).1]
    have hPq : (nextPrime k : ℚ) = 2*(t:ℚ)+1 := by exact_mod_cast hP
    have hfour : 4 < mass k := by
      rw [mass_prime_rule hk (by omega)]
      apply (lt_div_iff₀ hpos).mpr
      rw [hPq]
      nlinarith only [hupp, (show (0:ℚ) ≤ t by positivity)]
    linarith
  have hk3 : k = 3 := by
    have hn2 : k ≠ 2 := by
      rintro rfl
      have hsq : IsSquare (3:ℚ) := ⟨x, by simpa [mass_two, pow_two] using hx.symm⟩
      exact Nat.prime_three.prime.not_isSquare (Rat.isSquare_natCast_iff.mp hsq)
    obtain ⟨_, h5, h7, h11, h13⟩ := small_masses
    interval_cases k <;> first | rfl | contradiction | solve | norm_num at hk | norm_num [h5, h7, h11, h13] at hhigh
  have hx3 : x = 5/3 := (sq_eq_sq₀ (by linarith) (by norm_num : (0:ℚ) ≤ 5/3)).mp (by rw [hx, hk3, small_masses.1]; norm_num)
  have hsmul := (div_eq_iff hmpos.ne').mp hx3
  exact_mod_cast (by linarith only [hsmul] : 3*(s:ℚ) = 5*m)

private theorem sigma_step {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p^(e+1)) = p * σ 1 (p^e) + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
  simp only [pow_succ', Finset.mul_sum, pow_zero]

private def residues (p : ℕ) : Finset ℕ :=
  if p = 3 then {0,1,3,4} else if p = 5 then {1,6} else {0,1,7,8}

private theorem sigma_not_five {p e : ℕ} (hp : p = 3 ∨ p = 5 ∨ p = 7)
    (ho : Odd (σ 1 (p^e))) : ¬ 5 ∣ σ 1 (p^e) := by
  have hpr : p.Prime := by rcases hp with rfl | rfl | rfl <;> decide
  have hclosed : ∀ j : Fin 10, j.val ∈ residues p → (p*j.val+1)%10 ∈ residues p := by
    rcases hp with rfl | rfl | rfl <;> decide
  have hin (n : ℕ) : σ 1 (p^n) % 10 ∈ residues p := by
    induction n with
    | zero => rcases hp with rfl | rfl | rfl <;> norm_num [residues]
    | succ n ih =>
      have hh := hclosed ⟨_, Nat.mod_lt _ (by decide)⟩ ih
      rw [sigma_step hpr]
      change (p * (σ 1 (p^n) % 10) + 1) % 10 ∈ residues p at hh
      rw [Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod] at hh
      exact hh
  have hex : 5 ∉ residues p := by rcases hp with rfl | rfl | rfl <;> decide
  intro hd
  have heq : σ 1 (p^e) % 10 = 5 := by obtain ⟨a, ha⟩ := ho; omega
  exact hex (heq ▸ hin e)

private theorem small_support {q a b r : ℕ} (hq : q = 5 ∨ q = 7) (hr : r.Prime)
    (hd : r ∣ F (3^a*q^b)) : r ≤ 5 := by
  have hqp : q.Prime := by rcases hq with rfl | rfl <;> decide
  rw [F_eq (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ hqp.ne_zero)),
    map_mul, map_pow, map_pow, extend_prime _ Nat.prime_three, extend_prime _ hqp, hr.dvd_mul] at hd
  have hs : r ∣ 60 := by
    rcases hd with h | h
    · exact (hr.dvd_of_dvd_pow h).trans (by decide : weight 3 ∣ 60)
    · exact (hr.dvd_of_dvd_pow h).trans (by rcases hq with rfl | rfl <;> decide)
  change r ∣ 4*(3*5) at hs
  rcases hr.dvd_mul.mp hs with h | h
  · exact (Nat.le_of_dvd (by decide) h).trans (by decide : 4 ≤ 5)
  rcases hr.dvd_mul.mp h with h | h
  · exact (Nat.le_of_dvd (by decide) h).trans (by decide : 3 ≤ 5)
  · exact Nat.le_of_dvd (by decide) h

/-- Every odd shifted input with two distinct prime divisors satisfies the conjecture,
with both exponents unrestricted. -/
theorem two_prime_case {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hop : Odd p)
    (hpq : p < q) (ha : 0 < a) :
    ¬ F (p^a*q^b) ∣ F (σ 1 (p^a*q^b)) := by
  let m := p^a*q^b
  have hp3 : 3 ≤ p := by obtain ⟨j,h⟩ := hop; have := hp.two_le; omega
  have hoq := hq.odd_of_ne_two (by omega)
  have hq5 : 5 ≤ q := by obtain ⟨j,h⟩ := hoq; omega
  have hm : 1 < m := (one_lt_pow' hp.one_lt ha.ne').trans_le (Nat.le_mul_of_pos_right _ (pow_pos hq.pos _))
  have hmo : Odd m := hop.pow.mul hoq.pow
  have hc := ((Nat.coprime_primes hp hq).mpr hpq.ne).pow_left a |>.pow_right b
  have hsprod : σ 1 m = σ 1 (p^a) * σ 1 (q^b) := isMultiplicative_sigma.map_mul_of_coprime hc
  have hprod : abundancy m = abundancy (p^a) * abundancy (q^b) := by
    simp only [abundancy, hsprod, m, Nat.cast_mul, div_mul_div_comm]
  have hupper (A B : ℚ) (hA : (p:ℚ) ≤ A*(p-1)) (hB : (q:ℚ) ≤ B*(q-1)) : abundancy m < A*B := by
    rw [hprod]
    apply mul_lt_mul'' ((abundancy_prime_pow hp a).trans_le (upper_factor hp.one_lt hA))
      ((abundancy_prime_pow hq b).trans_le (upper_factor hq.one_lt hB)) <;> unfold abundancy <;> positivity
  have hp3q : (3:ℚ) ≤ p := by exact_mod_cast hp3
  have hq5q : (5:ℚ) ≤ q := by exact_mod_cast hq5
  have hu : abundancy m < 15/8 := by convert hupper (3/2) (5/4) (by linarith) (by linarith) using 1; norm_num
  change ¬ F m ∣ F (σ 1 m)
  intro hd
  have hlo : 5/3 ≤ abundancy m := le_of_not_gt (fun h ↦ low_index hm hmo h hd)
  have hpEq : p = 3 := by
    by_contra h
    have hp5 : 5 ≤ p := by obtain ⟨j,hj⟩ := hop; omega
    have := hupper (5/4) (5/4) (by linarith [show (5:ℚ) ≤ p by exact_mod_cast hp5]) (by linarith)
    linarith
  have hq10 : q < 11 := by
    by_contra! h
    have := hupper (3/2) (11/10) (by linarith) (by linarith [show (11:ℚ) ≤ q by exact_mod_cast h])
    linarith
  have hqEq : q = 5 ∨ q = 7 := by interval_cases q <;> first | decide | norm_num at hq
  have hupperN : 8*σ 1 m < 15*m := by
    unfold abundancy at hu
    rw [div_lt_div_iff₀ (by exact_mod_cast (show 0 < m by omega)) (by norm_num)] at hu
    exact_mod_cast (by linarith only [hu] : 8*((σ 1 m : ℕ):ℚ) < 15*m)
  have hso : Odd (σ 1 m) := by
    obtain ⟨e, v, hv, hs, hg⟩ := sigma_gap hmo hd
    have hvm : m ≤ v := by omega
    cases e with
    | zero => simpa [hs] using hv
    | succ e =>
      have h2 : 2 ≤ 2^(e+1) := by rw [pow_succ]; have := Nat.two_pow_pos e; omega
      have := Nat.mul_le_mul h2 hvm
      omega
  have hsm : ∀ r, Nat.Prime r → r ∣ F m → r ≤ 5 := by
    intro r hr hrm
    exact small_support hqEq hr (by simpa [m, hpEq] using hrm)
  have he := small_quotient hmo hso (lt_sigma hm) hupperN hsm hd
  have h5d : 5 ∣ σ 1 m := by omega
  rw [hsprod] at hso h5d
  rcases (show Nat.Prime 5 by decide).dvd_mul.mp h5d with hd | hd
  · exact sigma_not_five (Or.inl hpEq) (hso.of_dvd_nat (dvd_mul_right _ _)) hd
  · exact sigma_not_five (Or.inr hqEq) (hso.of_dvd_nat (dvd_mul_left _ _)) hd

/-- Karttunen's nondivisibility for original indices with two distinct prime bases. -/
theorem A353794_two_prime_powers {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (ha : 0 < a) :
    ¬ F (shift (p^a*q^b)) ∣ F (σ 1 (shift (p^a*q^b))) := by
  rw [shift_eq (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)),
    map_mul, map_pow, map_pow, extend_prime _ hp, extend_prime _ hq]
  apply two_prime_case (Nat.prime_nth_prime _) (Nat.prime_nth_prime _) _ _ ha
  · exact (Nat.prime_nth_prime _).odd_of_ne_two (ne_of_gt (hp.two_le.trans_lt (successor_spec hp).1))
  · exact ((successor_spec hp).2.2 _ hq hpq).trans_lt (successor_spec hq).1

/-- The exact conjecture for all original indices n > 1 with at most two distinct
prime factors, counted before shifting the primes. -/
theorem A353794_at_most_two {n : ℕ} (hn : 1 < n) (hs : n.primeFactors.card ≤ 2) :
    ¬ F (shift n) ∣ F (σ 1 (shift n)) := by
  have hc := (Nat.nonempty_primeFactors.mpr hn).card_pos
  have hprod := Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
  have hpos (p : ℕ) (hp : p ∈ n.primeFactors) := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
    (by omega : n ≠ 0) (Nat.dvd_of_mem_primeFactors hp)
  rcases (show n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 by omega) with h | h
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
    have hmem : p ∈ n.primeFactors := hp ▸ Finset.mem_singleton_self p
    simp only [hp, Finset.prod_singleton] at hprod
    simpa only [← hprod] using A353794_prime_power (Nat.prime_of_mem_primeFactors hmem) (hpos p hmem)
  obtain ⟨p, q, hne, hpair⟩ := Finset.card_eq_two.mp h
  have hpm : p ∈ n.primeFactors := by simp [hpair]
  have hqm : q ∈ n.primeFactors := by simp [hpair]
  simp only [hpair, Finset.prod_pair hne] at hprod
  rcases lt_or_gt_of_ne hne with hl | hl
  · simpa only [← hprod] using A353794_two_prime_powers (b := n.factorization q)
      (Nat.prime_of_mem_primeFactors hpm) (Nat.prime_of_mem_primeFactors hqm) hl (hpos p hpm)
  · rw [mul_comm] at hprod
    simpa only [← hprod] using A353794_two_prime_powers (b := n.factorization p)
      (Nat.prime_of_mem_primeFactors hqm) (Nat.prime_of_mem_primeFactors hpm) hl (hpos q hqm)

end TwoPrimeFactors

section QuotientSpectrum

/-- Candidates for H(n) ≤ 9, proved exhaustive by simultaneous induction below. -/
private def light : List ℕ := [1, 2, 3, 4, 5, 6, 7, 9, 11, 13]
/-- Candidates for H(n)/n² > 4/27 in the other half of the same induction. -/
private def heavy : List ℕ := [1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 32, 64]

private def listedMass : ℕ → ℚ
  | 1 => 1
  | 2 => 3
  | 3 => 25/9
  | 4 => 9
  | 5 => 147/25
  | 6 => 25/3
  | 7 => 3025/441
  | 8 => 27
  | 9 => 625/81
  | 10 => 441/25
  | 11 => 169/25
  | 12 => 25
  | 13 => 289/81
  | 16 => 81
  | 17 => 9747/625
  | 19 => 13225/507
  | 32 => 243
  | 64 => 729
  | _ => 0

private theorem listed_mass {n : ℕ} (h : n ∈ light ∨ n ∈ heavy ∨ n = 17 ∨ n = 19) :
    mass n = listedMass n := by
  obtain ⟨m3, m5, m7, m11, m13⟩ := small_masses
  have m4 : mass 4 = 9 := by change mass (2^2) = _; rw [map_pow, mass_two]; norm_num
  have m8 : mass 8 = 27 := by change mass (2^3) = _; rw [map_pow, mass_two]; norm_num
  have m16 : mass 16 = 81 := by change mass (2^4) = _; rw [map_pow, mass_two]; norm_num
  have m32 : mass 32 = 243 := by change mass (2^5) = _; rw [map_pow, mass_two]; norm_num
  have m64 : mass 64 = 729 := by change mass (2^6) = _; rw [map_pow, mass_two]; norm_num
  have m6 : mass 6 = 25/3 := by change mass (2*3) = _; rw [map_mul, mass_two, m3]; norm_num
  have m9 : mass 9 = 625/81 := by change mass (3*3) = _; rw [map_mul, m3]; norm_num
  have m10 : mass 10 = 441/25 := by change mass (2*5) = _; rw [map_mul, mass_two, m5]; norm_num
  have m12 : mass 12 = 25 := by change mass (3*4) = _; rw [map_mul, m3, m4]; norm_num
  have m17 : mass 17 = 9747/625 := by
    have hP : nextPrime 17 = 19 := consecutive (by decide) (by decide) (by decide)
      (by intro j hl hu; interval_cases j ; decide)
    rw [mass_prime_rule (by decide : Nat.Prime 17) (by decide), hP]
    change (19:ℚ)^2 / (3*mass 9) = _
    rw [m9]
    norm_num
  have m19 : mass 19 = 13225/507 := by
    have hP : nextPrime 19 = 23 := consecutive (by decide) (by decide) (by decide)
      (by intro j hl hu; interval_cases j <;> decide)
    rw [mass_prime_rule (by decide : Nat.Prime 19) (by decide), hP]
    change (23:ℚ)^2 / (3*mass 11) = _
    rw [m11]
    norm_num
  simp only [light, heavy, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl <;>
    simp only [listedMass, map_one, mass_two, *]

private abbrev Adjacent (r t : ℕ) : Prop := r.Prime ∧ (2*t+1).Prime ∧
  r < 2*t+1 ∧ ∀ j ∈ List.range (2*t+1), r < j → ¬ Nat.Prime j

set_option maxRecDepth 8192 in
private theorem prime_table_low : ∀ t ∈ heavy, ∀ r ∈ List.range (2*t+1),
    Adjacent r t → r ∈ light := by decide

private theorem prime_table_high : ∀ t ∈ light, ∀ r ∈ List.range (2*t+1), Adjacent r t →
    (r ∈ light ∨ r ∈ heavy ∨ r = 17 ∨ r = 19) ∧
    (4*(r:ℚ)^2 < 27*listedMass r → r ∈ heavy) := by decide +kernel

private theorem product_table_low : ∀ a ∈ light, ∀ b ∈ light,
    listedMass a * listedMass b ≤ 9 → a*b ∈ light := by decide +kernel

private theorem product_table_high : ∀ a ∈ heavy, ∀ b ∈ heavy,
    4*((a:ℚ)*b)^2 < 27*(listedMass a * listedMass b) → a*b ∈ heavy := by decide +kernel

private def Classified (n : ℕ) : Prop :=
  (mass n ≤ 9 → n ∈ light) ∧ (4*(n:ℚ)^2 < 27*mass n → n ∈ heavy)

private theorem classified_prime {r : ℕ} (hr : r.Prime) (h : 2 < r)
    (ih : ∀ t < r, 0 < t → Classified t) : Classified r := by
  let P := nextPrime r
  let t := (P-1)/2
  have hP : P = 2*t+1 := odd_successor hr
  have ⟨hl, hu, hleast⟩ := successor_spec hr
  change r < P at hl
  change P ≤ 2*r at hu
  have ht : 2 ≤ t := by omega
  obtain ⟨lower, upper⟩ := ih t (by omega) (by omega)
  have hpos : 0 < 3*mass t := by linarith [(mass_bounds t ht).1]
  have hPr : P.Prime := Nat.prime_nth_prime _
  have hadj : Adjacent r t := ⟨hr, hP ▸ hPr, by omega, fun j hj hrj hjp ↦
    (List.mem_range.mp hj).not_ge (hP ▸ hleast j hjp hrj)⟩
  have hmem : r ∈ List.range (2*t+1) := List.mem_range.mpr (by omega)
  have hrec : mass r = (P:ℚ)^2 / (3*mass t) := mass_prime_rule hr h
  have hpq : (P:ℚ) = 2*(t:ℚ)+1 := by exact_mod_cast hP
  constructor
  · intro hlow
    rw [hrec, div_le_iff₀ hpos] at hlow
    have hh : 4*(t:ℚ)^2 < 27*mass t := by rw [hpq] at hlow; nlinarith only [hlow, show (0:ℚ) ≤ t by positivity]
    exact prime_table_low t (upper hh) r hmem hadj
  intro hhigh
  rw [hrec, ← mul_div_assoc, lt_div_iff₀ hpos] at hhigh
  have hlow : mass t ≤ 9 := by
    by_contra! hbad
    have hsq := pow_le_pow_left₀ (show (0:ℚ) ≤ P by positivity) (show (P:ℚ) ≤ 2*r by exact_mod_cast hu) 2
    nlinarith only [hhigh, hsq, mul_nonneg (sq_nonneg (r:ℚ)) (sub_nonneg.mpr hbad.le)]
  obtain ⟨hlst, hcheck⟩ := prime_table_high t (lower hlow) r hmem hadj
  apply hcheck
  rwa [← listed_mass hlst, hrec, ← mul_div_assoc, lt_div_iff₀ hpos]

private theorem one_le_mass {n : ℕ} (h : 0 < n) : 1 ≤ mass n := by
  rcases eq_or_lt_of_le (show 1 ≤ n by omega) with he | hgt
  · simp [← he]
  · linarith [(mass_bounds n (by omega)).1]

private theorem classified_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (haC : Classified a) (hbC : Classified b) : Classified (a*b) := by
  have ha1 := one_le_mass ha
  have hb1 := one_le_mass hb
  constructor
  · rw [map_mul]
    intro h
    have haL := haC.1 ((le_mul_of_one_le_right (by linarith : 0 ≤ mass a) hb1).trans h)
    have hbL := hbC.1 ((le_mul_of_one_le_left (by linarith : 0 ≤ mass b) ha1).trans h)
    exact product_table_low a haL b hbL (by rwa [← listed_mass (Or.inl haL), ← listed_mass (Or.inl hbL)])
  rw [map_mul, Nat.cast_mul]
  intro h
  have factor (a b : ℕ) (h : 4*((a:ℚ)*b)^2 < 27*(mass a*mass b))
      (hb : 0 ≤ mass b) : 4*(a:ℚ)^2 < 27*mass a := by
    by_contra! hn
    have := mul_le_mul hn (mass_le_sq b) hb (by positivity)
    nlinarith only [this, h]
  have haH := haC.2 (factor a b h (by linarith))
  have hbH := hbC.2 (factor b a (by simpa only [mul_comm] using h) (by linarith))
  exact product_table_high a haH b hbH (by rwa [← listed_mass (Or.inr (Or.inl haH)), ← listed_mass (Or.inr (Or.inl hbH))])

private theorem classified (n : ℕ) (hn : 0 < n) : Classified n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 2
    · interval_cases n <;> simp [Classified, light, heavy]
    by_cases hp : n.Prime
    · exact classified_prime hp (by omega) ih
    obtain ⟨a, b, ha, hb, h⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp hp
    subst n
    have hpos : 0 < a ∧ 0 < b := ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hn), Nat.pos_of_ne_zero (by rintro rfl; simp at hn)⟩
    exact classified_mul hpos.1 hpos.2 (ih a ha hpos.1) (ih b hb hpos.2)

/-- The complete list of positive integer quotients whose rational weight is at most nine. -/
theorem mass_le_nine_iff {k : ℕ} (hk : 0 < k) :
    mass k ≤ 9 ↔ k ∈ ([1,2,3,4,5,6,7,9,11,13] : List ℕ) := by
  refine ⟨(classified k hk).1, fun h ↦ ?_⟩
  rw [listed_mass (Or.inl h)]
  exact (by decide +kernel : ∀ j ∈ light, listedMass j ≤ 9) k h

private def ratios : List ℚ := [1,5/3,17/9,13/5,55/21,25/9]

private def rootFor : ℕ → ℚ
  | 1 => 1
  | 3 => 5/3
  | 7 => 55/21
  | 9 => 25/9
  | 11 => 13/5
  | 13 => 17/9
  | _ => 0

private theorem root_table : ∀ k ∈ light, IsSquare (listedMass k) → listedMass k < 9 →
    (rootFor k)^2 = listedMass k ∧ 0 ≤ rootFor k ∧ rootFor k ∈ ratios := by decide +kernel

private theorem necessary_ratios {a b : ℕ} (ha : Odd a) (hb : Odd b) (hl : b < 3*a)
    (hd : F a ∣ F b) : (b:ℚ)/a ∈ ratios := by
  obtain ⟨k, he⟩ := hd
  have hm := congrArg (fun v ↦ mass v) he
  simp only [map_mul, mass_F ha, mass_F hb] at hm
  let x : ℚ := (b:ℚ)/a
  have haQ : (0:ℚ) < a := by exact_mod_cast Nat.pos_of_ne_zero (odd_ne_zero ha)
  have hx : 0 < x := div_pos (by exact_mod_cast Nat.pos_of_ne_zero (odd_ne_zero hb)) haQ
  have h3 : x < 3 := (div_lt_iff₀ haQ).mpr (by exact_mod_cast hl)
  have hs : x^2 = mass k := by dsimp [x]; rw [div_pow, div_eq_iff (by positivity)]; linarith only [hm]
  have hkpos : 0 < k := by
    by_contra! h
    have hk : k = 0 := by omega
    rw [hk, _root_.map_zero] at hs
    exact (sq_pos_of_pos hx).ne' hs
  have h9 : mass k < 9 := by nlinarith only [hs, mul_pos (sub_pos.mpr h3) (by linarith : 0 < 3+x)]
  have hL := (mass_le_nine_iff hkpos).mp h9.le
  rw [listed_mass (Or.inl hL)] at hs h9
  obtain ⟨hsq, hsgn, hlist⟩ := root_table k hL ⟨x, by simpa only [pow_two] using hs.symm⟩ h9
  have heq := (sq_eq_sq₀ hx.le hsgn).mp (hs.trans hsq.symm)
  change x ∈ ratios
  rwa [heq]

private theorem transfer_ratio {a b u v : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hu : 0 < u) (hv : 0 < v)
    (hf : 0 < F v ∧ F v ∣ F u) (h : (b:ℚ)/a = (u:ℚ)/v) : F a ∣ F b := by
  have hab : b*v = u*a := by
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast ha) (by exact_mod_cast hv.ne')).mp h
  have he := congrArg (fun n : ℕ ↦ extend weight n) hab
  simp only [map_mul, ← F_eq (hb), ← F_eq (ha),
    ← F_eq hu.ne', ← F_eq hv.ne'] at he
  obtain ⟨k, hk⟩ := hf.2
  exact ⟨k, Nat.eq_of_mul_eq_mul_right hf.1 (by simpa only [hk, mul_comm, mul_left_comm, mul_assoc] using he)⟩

/-- Below three the ratio of odd inputs completely determines divisibility of
their transforms, with no bound on either input or on the integer quotient. -/
theorem divisibility_below_three {a b : ℕ} (ha : Odd a) (hb : Odd b) (hl : b < 3*a) :
    F a ∣ F b ↔ (b:ℚ)/a ∈ ([1,5/3,17/9,13/5,55/21,25/9] : List ℚ) := by
  refine ⟨necessary_ratios ha hb hl, fun h ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · exact transfer_ratio (u := 1) (v := 1) (odd_ne_zero ha) (odd_ne_zero hb) (by decide) (by decide) (by decide +kernel) (by simpa using h)
  · exact transfer_ratio (u := 5) (v := 3) (odd_ne_zero ha) (odd_ne_zero hb) (by decide) (by decide) (by decide +kernel) h
  · exact transfer_ratio (u := 17) (v := 9) (odd_ne_zero ha) (odd_ne_zero hb) (by decide) (by decide) (by decide +kernel) h
  · exact transfer_ratio (u := 13) (v := 5) (odd_ne_zero ha) (odd_ne_zero hb) (by decide) (by decide) (by decide +kernel) h
  · exact transfer_ratio (u := 55) (v := 21) (odd_ne_zero ha) (odd_ne_zero hb) (by decide) (by decide) (by decide +kernel) h
  · exact transfer_ratio (u := 25) (v := 9) (odd_ne_zero ha) (odd_ne_zero hb) (by decide) (by decide) (by decide +kernel) h

/-- An exact test for A353794 whenever the odd part of the divisor sum is less
than three times the odd shifted input. -/
theorem sigma_divisibility_below_three {m s e : ℕ} (hm : Odd m) (hs : Odd s)
    (he : σ 1 m = 2^e*s) (hl : s < 3*m) :
    F m ∣ F (σ 1 m) ↔ (s:ℚ)/m ∈ ([1,5/3,17/9,13/5,55/21,25/9] : List ℚ) := by
  rw [he, remove_twos _ (odd_ne_zero hs)]
  exact divisibility_below_three hm hs hl

end QuotientSpectrum

section ThreePrimeCheck

private def geom (p : ℕ) : ℕ → ℚ
  | 0 => 1
  | e+1 => 1 + geom p e / p

private theorem abundancy_eq_geom {p : ℕ} (hp : p.Prime) (e : ℕ) :
    abundancy (p^e) = geom p e := by
  induction e with
  | zero => simp [geom, abundancy]
  | succ e ih =>
    rw [geom, ← ih]
    unfold abundancy
    rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
    push_cast
    rw [pow_succ]
    field_simp [show (p:ℚ) ≠ 0 by exact_mod_cast hp.ne_zero]
    ring

private theorem geom_mono (p : ℕ) : Monotone (geom p) := by
  apply monotone_nat_of_le_succ
  intro e
  induction e with
  | zero => simp [geom]
  | succ e ih => exact add_le_add_right (div_le_div_of_nonneg_right ih (by positivity : (0:ℚ) ≤ p)) 1

/-- One exponent is either fixed at `start` or can be any integer at least `start`. -/
private structure Band where
  base : ℕ
  start : ℕ
  fixed : Bool

private def Band.low (s : Band) := geom s.base s.start
private def Band.high (s : Band) : ℚ :=
  if s.fixed then s.low else (s.base:ℚ)/(s.base-1)
private def Band.pin (s : Band) : Band := {s with fixed := true}
private def Band.bump (s : Band) : Band := {s with start := s.start+1, fixed := false}
private def Band.Valid (s : Band) (e : ℕ) : Prop :=
  s.base.Prime ∧ (if s.fixed then s.start = e else s.start ≤ e)

private theorem Band.branches {s : Band} {e : ℕ} (h : s.Valid e) :
    s.pin.Valid e ∨ s.bump.Valid e := by
  by_cases he : s.start = e
  · exact Or.inl ⟨h.1, he⟩
  · apply Or.inr
    refine ⟨h.1, ?_⟩
    have hh := h.2
    split at hh <;> simp_all [Band.bump]
    omega

private theorem Band.bounds {s : Band} {e : ℕ} (h : s.Valid e) :
    0 < s.low ∧ s.low ≤ geom s.base e ∧ geom s.base e ≤ s.high ∧
    (s.fixed = false → geom s.base e < s.high) := by
  have hpos : 0 < s.low := (show (0:ℚ) < geom s.base 0 by norm_num [geom]).trans_le
    (geom_mono _ (Nat.zero_le _))
  have hu := abundancy_prime_pow h.1 e
  rw [abundancy_eq_geom h.1] at hu
  obtain ⟨_, hh⟩ := h
  cases hf : s.fixed <;> simp [hf] at hh ⊢
  · exact ⟨hpos, geom_mono _ hh, by simpa [Band.high, hf] using hu.le, by simpa [Band.high, hf] using hu⟩
  · subst e
    exact ⟨hpos, le_rfl, by simp [Band.high, hf, Band.low]⟩

private abbrev Separates (R : ℚ) (a b c : Band) : Prop :=
  R < a.low*b.low*c.low ∨ a.high*b.high*c.high < R ∨
    (a.high*b.high*c.high = R ∧ (a.fixed = false ∨ b.fixed = false ∨ c.fixed = false))

private theorem not_separates {a b c : Band} {i j k : ℕ}
    (ha : a.Valid i) (hb : b.Valid j) (hc : c.Valid k) :
    ¬ Separates (geom a.base i * geom b.base j * geom c.base k) a b c := by
  obtain ⟨al, aL, aH, aS⟩ := Band.bounds ha
  obtain ⟨bl, bL, bH, bS⟩ := Band.bounds hb
  obtain ⟨cl, cL, cH, cS⟩ := Band.bounds hc
  have ap := al.trans_le aL
  have bp := bl.trans_le bL
  have cp := cl.trans_le cL
  have ahi := ap.trans_le aH
  have bhi := bp.trans_le bH
  have chi := cp.trans_le cH
  rintro (h | h | ⟨h, hf | hf | hf⟩)
  · exact h.not_ge (by gcongr)
  · exact h.not_ge (by gcongr)
  · exact h.symm.not_lt ((mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (aS hf) bp) cp).trans_le (by gcongr))
  · exact h.symm.not_lt ((mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (bS hf) ap) cp).trans_le (by gcongr))
  · exact h.symm.not_lt ((mul_lt_mul_of_pos_left (cS hf) (mul_pos ap bp)).trans_le (by gcongr))

private def Band.width (s : Band) := s.high / s.low

/-- Test the product of three geometric-sum bounds with exact rationals. Splitting
an exponent only at its current lower endpoint covers all its larger values. -/
private def checkBox : ℕ → ℚ → Band → Band → Band → Bool
  | 0, R, a, b, c => decide (Separates R a b c)
  | fuel+1, R, a, b, c =>
    if Separates R a b c then true
    else if b.width ≤ a.width ∧ c.width ≤ a.width then
      checkBox fuel R a.pin b c && checkBox fuel R a.bump b c
    else if c.width ≤ b.width then
      checkBox fuel R a b.pin c && checkBox fuel R a b.bump c
    else checkBox fuel R a b c.pin && checkBox fuel R a b c.bump

private theorem checkBox_sound (fuel : ℕ) {a b c : Band} {i j k : ℕ}
    (ha : a.Valid i) (hb : b.Valid j) (hc : c.Valid k) :
    checkBox fuel (geom a.base i * geom b.base j * geom c.base k) a b c = false := by
  induction fuel generalizing a b c with
  | zero => exact decide_eq_false (not_separates ha hb hc)
  | succ fuel ih =>
    rw [checkBox, if_neg (not_separates ha hb hc)]
    split
    · rcases Band.branches ha with h | h
      · exact Bool.and_eq_false_iff.mpr (Or.inl (ih h hb hc))
      · exact Bool.and_eq_false_iff.mpr (Or.inr (ih h hb hc))
    · split
      · rcases Band.branches hb with h | h
        · exact Bool.and_eq_false_iff.mpr (Or.inl (ih ha h hc))
        · exact Bool.and_eq_false_iff.mpr (Or.inr (ih ha h hc))
      · rcases Band.branches hc with h | h
        · exact Bool.and_eq_false_iff.mpr (Or.inl (ih ha hb h))
        · exact Bool.and_eq_false_iff.mpr (Or.inr (ih ha hb h))

private def startBand (p : ℕ) : Band := ⟨p, 1, false⟩

private def smallPrimes : List ℕ :=
  [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]

private theorem smallPrimes_complete : ∀ p ∈ List.range 136, 5 ≤ p → Nat.Prime p →
    p ∈ smallPrimes := by decide +kernel

private def candidateIndices : List ℚ := [5/3,17/9,2]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- All 435 pairs of primes and all three candidate indices pass in at most 13 splits. -/
private theorem box_certificate : ∀ q ∈ smallPrimes, ∀ r ∈ smallPrimes, q < r →
    ∀ R ∈ candidateIndices, checkBox 13 R (startBand 3) (startBand q) (startBand r) = true := by
  decide +kernel

private theorem abundancy_mul {u v : ℕ} (h : Nat.Coprime u v) :
    abundancy (u*v) = abundancy u * abundancy v := by
  simp only [abundancy, isMultiplicative_sigma.map_mul_of_coprime h, Nat.cast_mul, div_mul_div_comm]

private theorem triple_index {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (a b c : ℕ) :
    abundancy (p^a*q^b*r^c) = geom p a * geom q b * geom r c := by
  have cop {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (h : x < y) (i j : ℕ) :=
    ((Nat.coprime_primes hx hy).mpr h.ne).pow_left i |>.pow_right j
  rw [abundancy_mul ((cop hp hr (hpq.trans hqr) a c).mul_left (cop hq hr hqr b c)),
    abundancy_mul (cop hp hq hpq a b), abundancy_eq_geom hp, abundancy_eq_geom hq, abundancy_eq_geom hr]

private theorem three_candidates {m : ℕ} (hm : 1 < m) (ho : Odd m) (hu : abundancy m < 13/5)
    (hd : F m ∣ F (σ 1 m)) : abundancy m ∈ candidateIndices := by
  obtain ⟨e, s, hs, hsplit, hg⟩ := sigma_gap ho hd
  have h1 := lt_sigma hm
  have hmQ : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have huN : 5*σ 1 m < 13*m := by
    unfold abundancy at hu
    rw [div_lt_div_iff₀ hmQ (by norm_num)] at hu
    exact_mod_cast (by linarith only [hu] : 5*((σ 1 m : ℕ):ℚ) < 13*m)
  cases e with
  | zero =>
    simp only [pow_zero, one_mul] at hsplit
    rw [hsplit] at hd h1 huN
    have hh := necessary_ratios ho hs (by omega) hd
    have hlt : 1 < (s:ℚ)/m := (one_lt_div hmQ).mpr (by exact_mod_cast h1)
    unfold abundancy at hu ⊢
    rw [hsplit] at hu ⊢
    simp only [ratios, candidateIndices, List.mem_cons, List.not_mem_nil, or_false] at hh ⊢
    rcases hh with h | h | h | h | h | h <;> first | exact Or.inl h | exact Or.inr (Or.inl h) | linarith
  | succ e =>
    have h2 : 2 ≤ 2^(e+1) := by rw [pow_succ]; have := Nat.two_pow_pos e; omega
    have hss := Nat.mul_le_mul_right s h2
    have hse : m = s := by rcases hg with hg | hg <;> omega
    subst s
    have he2 : 2^(e+1) = 2 := by
      by_contra h
      have h3 : 3 ≤ 2^(e+1) := by omega
      have := Nat.mul_le_mul_right m h3
      omega
    rw [he2] at hsplit
    suffices abundancy m = 2 by simp [candidateIndices, this]
    simp [abundancy, hsplit, hmQ.ne']

private theorem geom_one_le (p e : ℕ) : 1 ≤ geom p e := geom_mono p (Nat.zero_le e)

private theorem triple_upper {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (A B C : ℚ) (hA : (p:ℚ) ≤ A*(p-1))
    (hB : (q:ℚ) ≤ B*(q-1)) (hC : (r:ℚ) ≤ C*(r-1)) :
    abundancy (p^a*q^b*r^c) < A*B*C := by
  have fac {t : ℕ} (ht : t.Prime) (e : ℕ) (U : ℚ) (h : (t:ℚ) ≤ U*(t-1)) : geom t e < U := by
    rw [← abundancy_eq_geom ht]
    exact (abundancy_prime_pow ht _).trans_le (upper_factor ht.one_lt h)
  have pos (t e : ℕ) : 0 ≤ geom t e := (by decide : (0:ℚ) ≤ 1).trans (geom_one_le t e)
  rw [triple_index hp hq hr hpq hqr]
  exact mul_lt_mul'' (mul_lt_mul'' (fac hp a A hA) (fac hq b B hB) (pos _ _) (pos _ _))
    (fac hr c C hC) (mul_nonneg (pos _ _) (pos _ _)) (pos _ _)

private theorem two_le_exp {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : 0 < e)
    (hs : Odd (σ 1 (p^e))) : 2 ≤ e := by
  by_contra! hl
  have h1 : e = 1 := by omega
  rw [h1, sigma_one_apply_prime_pow hp] at hs
  simp [Finset.sum_range_succ] at hs
  obtain ⟨x, hx⟩ := ho
  obtain ⟨y, hy⟩ := hs
  omega

/-- The conjecture at shifted inputs with three distinct odd prime bases. -/
theorem three_prime_case {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hop : Odd p)
    (hpq : p < q) (hqr : q < r) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ¬ F (p^a*q^b*r^c) ∣ F (σ 1 (p^a*q^b*r^c)) := by
  let m := p^a*q^b*r^c
  have hp3 : 3 ≤ p := by obtain ⟨v,h⟩ := hop; have := hp.two_le; omega
  have hoq := hq.odd_of_ne_two (by omega)
  have hor := hr.odd_of_ne_two (by omega)
  have hq5 : 5 ≤ q := by obtain ⟨v,h⟩ := hoq; omega
  have hr7 : 7 ≤ r := by obtain ⟨v,h⟩ := hor; omega
  have hm : 1 < m := (one_lt_pow' hp.one_lt ha.ne').trans_le
    ((Nat.le_mul_of_pos_right _ (pow_pos hq.pos b)).trans (Nat.le_mul_of_pos_right _ (pow_pos hr.pos c)))
  have hmo : Odd m := (hop.pow.mul hoq.pow).mul hor.pow
  have hi : abundancy m = geom p a * geom q b * geom r c := triple_index hp hq hr hpq hqr a b c
  have up := triple_upper (a:=a) (b:=b) (c:=c) hp hq hr hpq hqr
  have hpQ : (3:ℚ) ≤ p := by exact_mod_cast hp3
  have hqQ : (5:ℚ) ≤ q := by exact_mod_cast hq5
  have hrQ : (7:ℚ) ≤ r := by exact_mod_cast hr7
  have hu : abundancy m < 35/16 := by convert up (3/2) (5/4) (7/6) (by linarith) (by linarith) (by linarith) using 1; norm_num
  intro hd
  have hlist := three_candidates hm hmo (by linarith only [hu]) hd
  have hchoices := hlist
  simp only [candidateIndices, List.mem_cons, List.not_mem_nil, or_false] at hchoices
  have hlo : 5/3 ≤ abundancy m := by rcases hchoices with h | h | h <;> linarith
  have hpeq : p = 3 := by
    by_contra h
    have hp5 : 5 ≤ p := by obtain ⟨v,h⟩ := hop; omega
    have hq7 : 7 ≤ q := by obtain ⟨v,h⟩ := hoq; omega
    have hr11 : 11 ≤ r := by
      by_contra! hl
      have hr8 : 8 ≤ r := by omega
      interval_cases r <;> norm_num at hr
    have hU : abundancy m < (5/4)*(7/6)*(11/10) := up _ _ _
      (by linarith [show (5:ℚ) ≤ p by exact_mod_cast hp5])
      (by linarith [show (7:ℚ) ≤ q by exact_mod_cast hq7])
      (by linarith [show (11:ℚ) ≤ r by exact_mod_cast hr11])
    linarith
  have hrBound : r < 136 := by
    by_contra! hlarge
    have hr136 : (136:ℚ) ≤ r := by exact_mod_cast hlarge
    have hU : abundancy m < (3/2)*(5/4)*(136/135) := up _ _ _ (by linarith) (by linarith) (by linarith)
    have heq : abundancy m = 5/3 := by rcases hchoices with h | h | h <;> linarith
    have hqsmall : q < 11 := by
      by_contra! h11
      have hV : abundancy m < (3/2)*(11/10)*(136/135) := up _ _ _ (by linarith)
        (by linarith [show (11:ℚ) ≤ q by exact_mod_cast h11]) (by linarith)
      linarith
    have hqcases : q = 5 ∨ q = 7 := by interval_cases q <;> first | decide | norm_num at hq
    have hsEq : 3*σ 1 m = 5*m := by
      have h := (div_eq_div_iff (by exact_mod_cast (show m ≠ 0 by omega)) (by norm_num : (3:ℚ) ≠ 0)).mp heq
      exact_mod_cast (by linarith only [h] : 3*((σ 1 m : ℕ):ℚ) = 5*m)
    have hodd : Odd (σ 1 m) := by obtain ⟨v,hv⟩ := hmo; exact ⟨(σ 1 m)/2, by omega⟩
    have cop {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (h : x < y) (i j : ℕ) :=
      ((Nat.coprime_primes hx hy).mpr h.ne).pow_left i |>.pow_right j
    change Odd (σ 1 (p^a*q^b*r^c)) at hodd
    rw [isMultiplicative_sigma.map_mul_of_coprime ((cop hp hr (hpq.trans hqr) a c).mul_left (cop hq hr hqr b c)),
      isMultiplicative_sigma.map_mul_of_coprime (cop hp hq hpq a b)] at hodd
    have hodd2 := hodd.of_dvd_nat (dvd_mul_right _ _)
    have ha2 := two_le_exp hp hop ha (hodd2.of_dvd_nat (dvd_mul_right _ _))
    have hb2 := two_le_exp hq hoq hb (hodd2.of_dvd_nat (dvd_mul_left _ _))
    have hga : 13/9 ≤ geom p a := (by norm_num [hpeq, geom] : 13/9 ≤ geom p 2).trans (geom_mono p ha2)
    have hgb : 57/49 ≤ geom q b := by
      apply le_trans _ (geom_mono q hb2)
      rcases hqcases with h | h <;> norm_num [h, geom]
    have hge : 13/9 * (57/49) * 1 ≤ abundancy m := by
      rw [hi]
      exact mul_le_mul (mul_le_mul hga hgb (by norm_num) (by linarith)) (geom_one_le r c) (by norm_num) (mul_nonneg (by linarith) (by linarith))
    linarith only [hge, heq]
  have hqm := smallPrimes_complete q (List.mem_range.mpr (by omega)) hq5 hq
  have hrm := smallPrimes_complete r (List.mem_range.mpr hrBound) (by omega) hr
  have check := box_certificate q hqm r hrm hqr _ hlist
  have haV : (startBand p).Valid a := ⟨hp, ha⟩
  have hbV : (startBand q).Valid b := ⟨hq, hb⟩
  have hcV : (startBand r).Valid c := ⟨hr, hc⟩
  have hfalse := checkBox_sound 13 haV hbV hcV
  change checkBox 13 (geom p a * geom q b * geom r c) (startBand p) (startBand q) (startBand r) = false at hfalse
  rw [← hi, hpeq] at hfalse
  exact Bool.noConfusion (check.symm.trans hfalse)

/-- Karttunen's nondivisibility at original indices with three ordered prime bases. -/
theorem A353794_three_prime_powers {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ¬ F (shift (p^a*q^b*r^c)) ∣ F (σ 1 (shift (p^a*q^b*r^c))) := by
  rw [shift_eq (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero))
    (pow_ne_zero _ hr.ne_zero)), map_mul, map_mul, map_pow, map_pow, map_pow,
    extend_prime _ hp, extend_prime _ hq, extend_prime _ hr]
  exact three_prime_case (Nat.prime_nth_prime _) (Nat.prime_nth_prime _) (Nat.prime_nth_prime _)
    ((Nat.prime_nth_prime _).odd_of_ne_two (ne_of_gt (hp.two_le.trans_lt (successor_spec hp).1)))
    (((successor_spec hp).2.2 _ hq hpq).trans_lt (successor_spec hq).1)
    (((successor_spec hq).2.2 _ hr hqr).trans_lt (successor_spec hr).1) ha hb hc

/-- Every original index with at most three distinct prime factors satisfies Karttunen's
conjecture, with no bound on its exponents. -/
theorem A353794_at_most_three {n : ℕ} (hn : 1 < n) (hs : n.primeFactors.card ≤ 3) :
    ¬ F (shift n) ∣ F (σ 1 (shift n)) := by
  by_cases h2 : n.primeFactors.card ≤ 2
  · exact A353794_at_most_two hn h2
  have h3 : n.primeFactors.card = 3 := by omega
  let f := n.primeFactors.orderEmbOfFin h3
  have hm (i : Fin 3) : f i ∈ n.primeFactors := Finset.orderEmbOfFin_mem _ _ i
  have hp (i : Fin 3) := Nat.prime_of_mem_primeFactors (hm i)
  have he (i : Fin 3) := (hp i).factorization_pos_of_dvd (by omega : n ≠ 0) (Nat.dvd_of_mem_primeFactors (hm i))
  have h01 := f.strictMono (by decide : (0:Fin 3) < 1)
  have h12 := f.strictMono (by decide : (1:Fin 3) < 2)
  have hset : {f 0, f 1, f 2} = n.primeFactors := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, hm]
    · simp [h3, h01.ne, h12.ne, (h01.trans h12).ne]
  have hprod := Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
  simp [← hset, h01.ne, h12.ne, (h01.trans h12).ne, ← mul_assoc] at hprod
  have result := A353794_three_prime_powers (hp 0) (hp 1) (hp 2) h01 h12 (he 0) (he 1) (he 2)
  simpa only [← hprod] using result

/-- Anywhere below ordinary abundancy 13/5, only these three exact
divisor-sum equations can be exceptional, and each equation suffices. -/
theorem abundancy_below_thirteen_fifths {m : ℕ} (hm : 1 < m) (ho : Odd m)
    (hu : abundancy m < 13/5) :
    F m ∣ F (σ 1 m) ↔ abundancy m ∈ ([5/3,17/9,2] : List ℚ) := by
  refine ⟨three_candidates hm ho hu, fun h ↦ ?_⟩
  have hz := odd_ne_zero ho
  have hs := (ArithmeticFunction.sigma_pos 1 m hz).ne'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · exact transfer_ratio (u := 5) (v := 3) hz hs (by decide) (by decide) (by decide +kernel) h
  · exact transfer_ratio (u := 17) (v := 9) hz hs (by decide) (by decide) (by decide +kernel) h
  · exact transfer_ratio (u := 2) (v := 1) hz hs (by decide) (by decide) (by decide +kernel) (by simpa [abundancy] using h)

end ThreePrimeCheck

end
end PrimeSupport
