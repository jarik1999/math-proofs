import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.ZMod.Basic

/-! # Bipartiteness of loopless modular product graphs

Formalization of MathOverflow question 518349. The edge condition is imposed on all
pairs, including equal endpoints. The modulus can be any positive integer.
-/

namespace ModularProductGraph

/-- The two congruences in the question, with the intermediate residue explicit. -/
def Joined (N D D₂ A : ℕ) (u v : ZMod N) : Prop :=
  ∃ w : ZMod N, (u * v) ^ D = w ∧ w ^ D₂ + (A : ZMod N) = 0

theorem joined_iff (N D D₂ A : ℕ) (u v : ZMod N) :
    Joined N D D₂ A u v ↔ (u * v) ^ (D * D₂) = -(A : ZMod N) := by
  simp [Joined, pow_mul, eq_neg_iff_add_eq_zero]

/-- The graph of the relation when the congruences give no self-pairs. -/
def graph (N D D₂ A : ℕ) (h : ∀ u, ¬ Joined N D D₂ A u u) :
    SimpleGraph (ZMod N) where
  Adj := Joined N D D₂ A
  symm := ⟨by intro u v huv; simpa [Joined, mul_comm] using huv⟩
  loopless := ⟨h⟩

private theorem associated_prime_power {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    {x : ZMod (p ^ k)} (hx : x ≠ 0) :
    ∃ i : ℕ, Associated x ((p : ZMod (p ^ k)) ^ i) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨i, u, hu, hval⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (fun h => hx ((ZMod.val_eq_zero x).mp h)) p hp.ne_one
  have hx' : x = (p : ZMod (p ^ k)) ^ i * (u : ZMod (p ^ k)) := by
    calc x = (x.val : ZMod (p ^ k)) := (ZMod.natCast_zmod_val x).symm
         _ = _ := by rw [hval, Nat.cast_mul, Nat.cast_pow]
  exact ⟨i, hx' ▸ associated_mul_unit_left _ _ ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).2 hu)⟩

private theorem comparable {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (a b : ZMod (p ^ k)) :
    a ∣ b ∨ b ∣ a := by
  by_cases ha : a = 0
  · exact Or.inr (ha ▸ dvd_zero b)
  by_cases hb : b = 0
  · exact Or.inl (hb ▸ dvd_zero a)
  obtain ⟨i, hi⟩ := associated_prime_power hp hk ha
  obtain ⟨j, hj⟩ := associated_prime_power hp hk hb
  rcases le_total i j with hij | hji
  · exact Or.inl (hi.dvd_iff_dvd_left.mpr (hj.dvd_iff_dvd_right.mpr (pow_dvd_pow _ hij)))
  · exact Or.inr (hj.dvd_iff_dvd_left.mpr (hi.dvd_iff_dvd_right.mpr (pow_dvd_pow _ hji)))

/-- A nonunit modulo a prime power is nilpotent, so it cannot fix a nonzero
residue by multiplication. -/
private theorem unit_of_fixes {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    {t c : ZMod (p ^ k)} (hc : c ≠ 0) (hfix : t * c = c) : IsUnit t := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_contra hn
  have hd : p ∣ t.val := by
    by_contra hnd
    apply hn
    simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).2 hnd
  obtain ⟨u, hu⟩ := hd
  have ht : t = (p : ZMod (p ^ k)) * (u : ZMod (p ^ k)) := by
    calc t = (t.val : ZMod (p ^ k)) := (ZMod.natCast_zmod_val t).symm
         _ = _ := by rw [hu, Nat.cast_mul]
  have hzero : t ^ k = 0 := by
    rw [ht, mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  have hf (j : ℕ) : t ^ j * c = c := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_assoc, ih, hfix]
  exact hc (by simpa only [hzero, zero_mul] using (hf k).symm)

/-- With nonzero fixed product modulo a prime power, three consecutive edges
imply the edge connecting the endpoints. -/
private theorem shortcut {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    {a b c d s : ZMod (p ^ k)} (hs : s ≠ 0)
    (hab : a * b = s) (hbc : b * c = s) (hcd : c * d = s) : a * d = s := by
  rcases comparable hp hk a c with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hfix : t * s = s := calc
      t * s = t * (a * b) := by rw [hab]
      _ = b * c := by rw [ht]; ac_rfl
      _ = s := hbc
    have h : t * (a * d) = t * s := calc
      t * (a * d) = c * d := by rw [ht]; ac_rfl
      _ = s := hcd
      _ = t * s := hfix.symm
    exact (unit_of_fixes hp hk hs hfix).mul_left_cancel h
  · have hfix : t * s = s := calc
      t * s = t * (b * c) := by rw [hbc]
      _ = a * b := by rw [ht]; ac_rfl
      _ = s := hab
    calc a * d = t * (c * d) := by rw [ht]; ac_rfl
         _ = s := by rw [hcd, hfix]

private theorem walk_parity {V : Type*} {G : SimpleGraph V} {R : V → V → Prop}
    (edge : ∀ {a b}, G.Adj a b → R a b)
    (three : ∀ {a b c d}, R a b → R b c → R c d → R a d)
    {x y} (walk : G.Walk x y) :
    (Odd walk.length → R x y) ∧ (Even walk.length → ∀ t, R t x → R t y) := by
  induction walk with
  | nil => simp
  | cons adj w ih =>
    constructor
    · intro h
      exact ih.2 (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp h)) _ (edge adj)
    · intro h t ht
      exact three ht (edge adj) (ih.1 (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp h)))

/-- An odd closed walk forces a diagonal solution. Labels need not be distinct
and the target residue is arbitrary. -/
theorem diagonal_of_odd_walk {V : Type*} {G : SimpleGraph V} {x : V}
    (walk : G.Walk x x) (hodd : Odd walk.length) (e : ℕ) (he : 0 < e)
    (N : ℕ) : 0 < N → ∀ (s : ZMod N) (f : V → ZMod N),
    (∀ {u v}, G.Adj u v → (f u * f v) ^ e = s) →
    ∃ z : ZMod N, (z * z) ^ e = s := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero => intro h; omega
  | one => intro _ s f edge; exact ⟨0, Subsingleton.elim _ _⟩
  | prime_pow p k hp hk =>
    intro _ s f edge
    by_cases hs : s = 0
    · exact ⟨0, by simp [hs, he.ne']⟩
    let R (u v : V) := f u ^ e * f v ^ e = s
    have hed : ∀ {u v}, G.Adj u v → R u v := by
      intro u v h
      simpa only [R, mul_pow] using edge h
    have hthree : ∀ {a b c d}, R a b → R b c → R c d → R a d :=
      fun h₁ h₂ h₃ => shortcut hp hk hs h₁ h₂ h₃
    exact ⟨f x, by simpa only [R, mul_pow] using (walk_parity hed hthree walk).1 hodd⟩
  | coprime a b ha hb hab iha ihb =>
    intro _ s f edge
    let E := ZMod.chineseRemainder hab
    let fa (v : V) := (E (f v)).1
    let fb (v : V) := (E (f v)).2
    have hedgeA : ∀ {u v}, G.Adj u v → (fa u * fa v) ^ e = (E s).1 := by
      intro u v h
      simpa [fa, map_pow, map_mul] using congrArg (fun z => (E z).1) (edge h)
    have hedgeB : ∀ {u v}, G.Adj u v → (fb u * fb v) ^ e = (E s).2 := by
      intro u v h
      simpa [fb, map_pow, map_mul] using congrArg (fun z => (E z).2) (edge h)
    obtain ⟨ra, hra⟩ := iha (by omega) _ _ hedgeA
    obtain ⟨rb, hrb⟩ := ihb (by omega) _ _ hedgeB
    refine ⟨E.symm (ra, rb), E.injective ?_⟩
    rw [map_pow, map_mul, E.apply_symm_apply]
    exact Prod.ext hra hrb

/-- Answer to MathOverflow 518349 for every positive modulus. -/
theorem bipartite (N D D₂ A : ℕ) (hN : 0 < N) (hD : 0 < D) (hD₂ : 0 < D₂)
    (h : ∀ u, ¬ Joined N D D₂ A u u) : (graph N D D₂ A h).IsBipartite := by
  apply SimpleGraph.two_colorable_iff_forall_loop_even.mpr
  intro u walk
  apply Nat.not_odd_iff_even.mp
  intro ho
  obtain ⟨z, hz⟩ := diagonal_of_odd_walk walk ho (D * D₂) (Nat.mul_pos hD hD₂) N hN
    (-(A : ZMod N)) id (fun {v w} hvw => (joined_iff N D D₂ A v w).1 hvw)
  exact h z ((joined_iff N D D₂ A z z).2 hz)

end ModularProductGraph

#print axioms ModularProductGraph.diagonal_of_odd_walk
#print axioms ModularProductGraph.bipartite
