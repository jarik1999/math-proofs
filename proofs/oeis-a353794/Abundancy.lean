import PrimeSupport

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

end
end PrimeSupport
