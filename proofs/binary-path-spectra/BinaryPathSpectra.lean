import BinaryPathSpectra.Continuant

/-! An exact count of the distinct characteristic polynomials in MathOverflow 514920. -/
namespace BinaryPathSpectra

open Matrix Polynomial
open scoped BigOperators

/-- The two consecutive continuants after reading the word from right to left. -/
def state {R : Type*} [CommRing R] (z : R) : List Bool → R × R
  | [] => (1, 0)
  | b :: w =>
    let (u, v) := state z w
    ((if b then z - 1 else z) * u - v, u)

/-- Mixed moments at one scalar, computed by homogeneous polynomial substitution. -/
def mixed {R : Type*} [CommRing R] (z : R) : ℕ → ℕ → ℕ → R
  | 0, _, j => (0 : R) ^ j
  | n + 1, i, j =>
    ∑ h ∈ Finset.range (i + 1),
      (i.choose h : R) * (-1 : R) ^ h * (z ^ (i - h) + (z - 1) ^ (i - h)) *
      mixed z n (i - h + j) h

/-- A square Hankel matrix whose entries use only the scalar and the indices. -/
def hankel {R : Type*} [CommRing R] (z : R) (n d : ℕ) : Matrix (Fin d) (Fin d) R :=
  fun i j => mixed z n (i.val + j.val) 0

private theorem state_charpoly (w : List Bool) :
    (state (X : ℤ[X]) w).1 = (tridiagMat w).charpoly := by
  induction w using List.twoStepInduction
  case cons_cons c b w h0 h1 =>
    rw [charpoly_tridiagMat_cons_cons, ← h0, ← h1]
    cases c <;> simp [state, bitVal]
  case nil => simp [state, Matrix.charpoly]
  case singleton c => cases c <;> simp [state, Matrix.charpoly, tridiagMat]

private theorem binomial_step {R : Type*} [CommRing R] (z u v : R) (i j : ℕ) :
    (∑ h ∈ Finset.range (i + 1),
      (i.choose h : R) * (-1 : R) ^ h * (z ^ (i - h) + (z - 1) ^ (i - h)) *
      (u ^ (i - h + j) * v ^ h)) =
    ((z - 1) * u - v) ^ i * u ^ j + (z * u - v) ^ i * u ^ j := by
  rw [show (z - 1) * u - v = (-1) * v + (z - 1) * u by ring, show z * u - v = (-1) * v + z * u by ring]
  rw [add_pow, add_pow, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  simp only [mul_pow, pow_add]
  ring

private theorem sum_prepend {R : Type*} [AddCommMonoid R] (n : ℕ) (F : List Bool → R) :
    (∑ b : Fin (n+1) → Bool, F (List.ofFn b)) =
      (∑ b : Fin n → Bool, F (true :: List.ofFn b)) +
      ∑ b : Fin n → Bool, F (false :: List.ofFn b) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp (fun b => F (List.ofFn b))]
  simp [Fintype.sum_prod_type]

private theorem mixed_eq_sum {R : Type*} [CommRing R] (z : R) (n i j : ℕ) :
    mixed z n i j =
      ∑ b : Fin n → Bool, (state z (List.ofFn b)).1 ^ i * (state z (List.ofFn b)).2 ^ j := by
  induction n generalizing i j with
  | zero => simp [mixed, state]
  | succ n ih =>
    rw [mixed, sum_prepend n (fun w => (state z w).1 ^ i * (state z w).2 ^ j), ← Finset.sum_add_distrib]
    simp_rw [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => binomial_step z _ _ i j

private def weighted {R : Type*} [CommRing R] {m : ℕ} (v w : Fin m → R) (d : ℕ) :
    Matrix (Fin d) (Fin d) R := fun i j => ∑ k, w k * v k ^ (i.val + j.val)

private def powers {R : Type*} [CommRing R] {m : ℕ} (v : Fin m → R) (d : ℕ) :
    Matrix (Fin m) (Fin d) R := fun k j => v k ^ j.val

private theorem weighted_factor {R : Type*} [CommRing R] {m : ℕ} (v w : Fin m → R) (d : ℕ) :
    weighted v w d = (powers v d)ᵀ * diagonal w * powers v d := by
  ext i j
  simp only [weighted, Matrix.mul_apply, Matrix.diagonal, Matrix.of_apply, Matrix.transpose_apply, powers, pow_add]
  simp [mul_assoc, mul_left_comm]

private theorem weighted_rank {R : Type*} [CommRing R] [IsDomain R] {m d : ℕ}
    (v w : Fin m → R) (hv : Function.Injective v) (hw : ∀ k, w k ≠ 0) (hmd : m ≤ d) :
    (weighted v w d).rank = m := by
  have hV := (Matrix.det_vandermonde_ne_zero_iff (v := v)).mpr hv
  have hD : (weighted v w m).det ≠ 0 := by
    rw [weighted_factor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero hV (Finset.prod_ne_zero_iff.mpr fun k _ => hw k)) hV
  have hsmall : (weighted v w m).rank = m := by simpa using Matrix.rank_of_det_ne_zero hD
  have hlow := (weighted v w d).rank_submatrix_le (Fin.castLE hmd) (Fin.castLE hmd)
  change (weighted v w m).rank ≤ (weighted v w d).rank at hlow
  rw [hsmall] at hlow
  refine le_antisymm ?_ hlow
  rw [weighted_factor, Matrix.mul_assoc]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

private theorem moment_rank {R ι : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [Fintype ι] [DecidableEq R] (f : ι → R) {d : ℕ} (hd : Fintype.card ι ≤ d) :
    Matrix.rank (Matrix.of fun i j : Fin d => ∑ k, f k ^ (i.val + j.val)) =
      (Finset.univ.image f).card := by
  classical
  let s := Finset.univ.image f
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let g (k : ι) : Fin s.card := e.symm ⟨f k, Finset.mem_image_of_mem f (Finset.mem_univ k)⟩
  let v (a : Fin s.card) : R := (e a).val
  let w (a : Fin s.card) : R := ((Finset.univ.filter fun k => g k = a).card : ℕ)
  have hvg (k : ι) : v (g k) = f k := by simp [v, g]
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (e a).property
    exact ⟨k, e.injective (Subtype.ext ((hvg k).trans hk))⟩
  have hw (a : Fin s.card) : w a ≠ 0 := by
    obtain ⟨k, hk⟩ := hg a
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨k, by simp [hk]⟩)
  have heq (i j : Fin d) : (∑ k, f k ^ (i.val + j.val)) = weighted v w d i j := by
    simpa only [weighted, w, hvg, Finset.sum_const, nsmul_eq_mul] using
      (Finset.univ.sum_fiberwise' g (fun a => v a ^ (i.val + j.val))).symm
  rw [show Matrix.of (fun i j : Fin d => ∑ k, f k ^ (i.val + j.val)) = weighted v w d from Matrix.ext heq]
  exact weighted_rank v w (Subtype.val_injective.comp e.injective) hw ((Finset.card_image_le.trans_eq Finset.card_univ).trans hd)

/-- The matrix on the right is built from n alone. Rank is taken over the polynomial domain. -/
theorem exact_count (n : ℕ) :
    distinctCharpolyCount n = (hankel (X : ℤ[X]) n (2 ^ n)).rank := by
  have h := moment_rank (fun b : Fin n → Bool => (tridiagMat (List.ofFn b)).charpoly) (d := 2 ^ n) (by simp)
  refine h.symm.trans (congrArg Matrix.rank (Matrix.ext fun i j => ?_))
  simp only [Matrix.of_apply, hankel, mixed_eq_sum, pow_zero, mul_one, state_charpoly]

/-- A common integer evaluation point that distinguishes all characteristic polynomials
at length n. -/
def base (n : ℕ) : ℕ := 2 * 3 ^ n + 1

private theorem coeff_bound (w : List Bool) (k : ℕ) :
    ((state (X : ℤ[X]) w).1.coeff k).natAbs ≤ 3 ^ w.length ∧
    ((state (X : ℤ[X]) w).2.coeff k).natAbs ≤ 3 ^ w.length := by
  induction w generalizing k with
  | nil => cases k <;> simp [state, Polynomial.coeff_one]
  | cons b w ih =>
    have hshift : ((X * (state (X : ℤ[X]) w).1).coeff k).natAbs ≤ 3 ^ w.length := by
      cases k <;> simp_all
    have hu := (ih k).1
    have hv := (ih k).2
    cases b <;> simp only [state, Bool.false_eq_true, ↓reduceIte, List.length_cons, pow_succ,
      sub_mul, one_mul, Polynomial.coeff_sub]
    · exact ⟨(Int.natAbs_sub_le _ _).trans (by omega), by omega⟩
    · have := Int.natAbs_sub_le ((X * (state (X : ℤ[X]) w).1).coeff k) ((state X w).1.coeff k)
      exact ⟨(Int.natAbs_sub_le _ _).trans (by omega), by omega⟩

private theorem bounded_eval_zero (B : ℕ) (p : ℤ[X])
    (hc : ∀ k, (p.coeff k).natAbs < B) (he : p.eval (B : ℤ) = 0) : p = 0 := by
  induction p using Polynomial.recOnHorner
  case MC p a hp ha _ =>
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hp
    have hsmall : a.natAbs < B := by simpa [hp] using hc 0
    have hd : (B : ℤ) ∣ a := ⟨-q.eval (B : ℤ), by
      simpa [hq, eq_neg_iff_add_eq_zero, add_comm, mul_neg] using he⟩
    exact (ha (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hsmall)).elim
  case M0 => rfl
  case MX p _ ih =>
    have hB : (B : ℤ) ≠ 0 := by have := hc 0; omega
    have hp := ih (fun k => by simpa using hc (k+1)) ((mul_eq_zero.mp (by simpa using he)).resolve_right hB)
    simp [hp]

private theorem eval_state (w : List Bool) (z : ℤ) :
    ((state (X : ℤ[X]) w).1.eval z, (state (X : ℤ[X]) w).2.eval z) = state z w := by
  induction w with
  | nil => simp [state]
  | cons b w ih =>
    cases b <;> simp [state, ← ih]

/-- Two words of the same length have the same characteristic polynomial precisely when
their scalar continuants agree at the explicit integer base. -/
theorem collision_iff {u v : List Bool} (h : u.length = v.length) :
    (tridiagMat u).charpoly = (tridiagMat v).charpoly ↔
      (state (base u.length : ℤ) u).1 = (state (base u.length : ℤ) v).1 := by
  let B := base u.length
  have ev (w : List Bool) : ((state (X : ℤ[X]) w).1).eval (B : ℤ) = (state (B : ℤ) w).1 := congrArg Prod.fst (eval_state w B)
  change _ ↔ (state (B : ℤ) u).1 = (state (B : ℤ) v).1
  rw [← ev, ← ev, ← state_charpoly, ← state_charpoly]
  refine ⟨congrArg (Polynomial.eval (B : ℤ)), fun he => sub_eq_zero.mp (bounded_eval_zero B _ ?_ (by simp [he]))⟩
  intro k
  rw [Polynomial.coeff_sub]
  have hu := (coeff_bound u k).1
  have hv := (coeff_bound v k).1
  rw [← h] at hv
  exact lt_of_le_of_lt (Int.natAbs_sub_le _ _) (by dsimp [B, base]; omega)

private theorem cast_state {R : Type*} [CommRing R] (z : ℤ) (w : List Bool) :
    (((state z w).1 : R), ((state z w).2 : R)) = state (z : R) w := by
  induction w with
  | nil => simp [state]
  | cons b w ih => cases b <;> simp [state, ← ih]

private theorem scalar_count (R : Type*) [CommRing R] [IsDomain R] [CharZero R] (n : ℕ) :
    distinctCharpolyCount n = (hankel (base n : R) n (2 ^ n)).rank := by
  classical
  let z : ℤ := base n
  let f (b : Fin n → Bool) := (tridiagMat (List.ofFn b)).charpoly
  let s := Finset.univ.image f
  let ev (p : ℤ[X]) : R := (p.eval z : ℤ)
  have eval_int (b : Fin n → Bool) : (f b).eval z = (state z (List.ofFn b)).1 := by
    simpa only [f, ← state_charpoly] using congrArg Prod.fst (eval_state (List.ofFn b) z)
  have hval (b : Fin n → Bool) : ev (f b) = (state (base n : R) (List.ofFn b)).1 := by
    dsimp only [ev]
    rw [eval_int]
    simpa [z] using congrArg Prod.fst (cast_state (R := R) z (List.ofFn b))
  have hinj : Set.InjOn ev (↑s) := by
    rintro _ ha _ hb he
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
    apply (collision_iff (by simp : (List.ofFn a).length = (List.ofFn b).length)).mpr
    have he' : (f a).eval z = (f b).eval z := Int.cast_injective (α := R) he
    simpa only [List.length_ofFn, eval_int, z] using he'
  have hcard := Finset.card_image_of_injOn hinj
  have h := moment_rank (fun b : Fin n → Bool => ev (f b)) (d := 2 ^ n) (by simp)
  rw [show Finset.univ.image (fun b => ev (f b)) = s.image ev by simp [s, Finset.image_image, Function.comp_def], hcard] at h
  refine h.symm.trans (congrArg Matrix.rank (Matrix.ext fun i j => ?_))
  simp only [Matrix.of_apply, hankel, mixed_eq_sum, pow_zero, mul_one, hval]

/-- The rank can be taken over the integers. -/
theorem integer_count (n : ℕ) :
    distinctCharpolyCount n = (hankel (base n : ℤ) n (2 ^ n)).rank := scalar_count ℤ n

/-- The paper's exact formula with ordinary rational matrix rank. -/
theorem rational_count (n : ℕ) :
    distinctCharpolyCount n = (hankel (base n : ℚ) n (2 ^ n)).rank := scalar_count ℚ n

/-- Recover a word from its two consecutive integer continuants.
The first inequality chooses the only possible initial bit on a valid pair. -/
def decode (z : ℤ) : ℕ → ℤ → ℤ → Option (List Bool)
  | 0, p, q => if p = 1 ∧ q = 0 then some [] else none
  | n + 1, p, q =>
    let b := decide (p ≤ (z - 1) * q)
    let r := (if b then z - 1 else z) * q - p
    (decode z n q r).map (b :: ·)

private theorem state_pos {z : ℤ} (hz : 3 ≤ z) (w : List Bool) :
    0 ≤ (state z w).2 ∧ (state z w).2 < (state z w).1 := by
  induction w with
  | nil => simp [state]
  | cons b w ih =>
    obtain ⟨hv, hu⟩ := ih
    have hm := mul_nonneg (show 0 ≤ z - 3 by omega) (show 0 ≤ (state z w).1 by omega)
    cases b <;> simp only [state, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> nlinarith

private theorem decode_state {z : ℤ} (hz : 3 ≤ z) (w : List Bool) :
    decode z w.length (state z w).1 (state z w).2 = some w := by
  induction w with
  | nil => simp [state, decode]
  | cons b w ih =>
    obtain ⟨hv, hu⟩ := state_pos hz w
    have hbit : decide (((if b then z - 1 else z) * (state z w).1 - (state z w).2) ≤
        (z - 1) * (state z w).1) = b := by
      cases b <;> simp <;> nlinarith
    simp only [List.length_cons, state, decode, hbit, sub_sub_cancel, ih, Option.map_some]

private theorem state_of_decode {z p q : ℤ} {n : ℕ} {v : List Bool}
    (hv : decode z n p q = some v) : v.length = n ∧ state z v = (p, q) := by
  induction n generalizing p q v with
  | zero =>
    simp only [decode] at hv
    split at hv <;> simp_all [state]
  | succ n ih =>
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hv
    obtain ⟨hlen, hs⟩ := ih hw
    simp [state, hlen, hs]

/-- For the numerator of one word, testing integer denominators from zero up to p-1
recovers precisely all the words of the same length and spectrum. -/
theorem fibre_iff (u v : List Bool) :
    let z : ℤ := base u.length
    let p := (state z u).1
    (u.length = v.length ∧ (tridiagMat u).charpoly = (tridiagMat v).charpoly) ↔
      ∃ q : ℤ, 0 ≤ q ∧ q < p ∧ decode z u.length p q = some v := by
  let z : ℤ := base u.length
  change (_ ∧ _) ↔ ∃ q : ℤ, 0 ≤ q ∧ q < (state z u).1 ∧ decode z u.length (state z u).1 q = some v
  have hz : 3 ≤ z := by
    have hpow : 0 < (3 : ℕ) ^ u.length := pow_pos (by decide) _
    exact Int.ofNat_le.mpr (show 3 ≤ base u.length by unfold base; omega)
  constructor
  · rintro ⟨hlen, he⟩
    have hp : (state z u).1 = (state z v).1 := (collision_iff hlen).mp he
    exact ⟨(state z v).2, (state_pos hz v).1, hp ▸ (state_pos hz v).2, by rw [hp, hlen]; exact decode_state hz v⟩
  · rintro ⟨q, _, _, hq⟩
    obtain ⟨hlen, hs⟩ := state_of_decode hq
    exact ⟨hlen.symm, (collision_iff hlen.symm).mpr (congrArg Prod.fst hs).symm⟩

end BinaryPathSpectra
