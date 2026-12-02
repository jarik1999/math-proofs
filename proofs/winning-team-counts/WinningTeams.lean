import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Colex
import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Counts of winning or tied fixed-size teams in a weighted majority game. -/

open Finset

namespace WinningTeams

def teams (n k : ℕ) : Finset (Finset (Fin n)) := univ.powersetCard k

def score {n : ℕ} (a : Fin n → ℝ) (s : Finset (Fin n)) : ℝ := ∑ i ∈ s, a i

noncomputable def count {n : ℕ} (k : ℕ) (a : Fin n → ℝ) : ℕ :=
  ((teams n k).filter fun s => score a sᶜ ≤ score a s).card

def Admissible {n : ℕ} (a : Fin n → ℝ) : Prop :=
  (∀ i, 0 < a i) ∧ ∀ i, a i ≤ ∑ j ∈ univ.erase i, a j

def NoGaps (n k : ℕ) : Prop :=
  ∀ m, (n - 1).choose (k - 1) ≤ m → m ≤ n.choose k →
    ∃ a : Fin n → ℝ, Admissible a ∧ count k a = m

private def bits {n : ℕ} (s : Finset (Fin n)) : ℕ := ∑ i ∈ s, 2 ^ i.val

private def cut (q k t : ℕ) : ℕ :=
  ((teams (q + 1) k).filter fun s => 2 ^ q ≤ bits s + t).card

/-- Integer skills for the strict-majority construction, indexed from zero. -/
def weights (n k t : ℕ) (i : Fin n) : ℕ := (2 * k - n) * 2 ^ i.val + 2 * t

private theorem bits_injective (n : ℕ) : Function.Injective (@bits n) := by
  intro s t h
  apply (Finset.map_injective (Fin.valEmbedding : Fin n ↪ ℕ))
  apply Finset.geomSum_injective (n := 2) (by decide)
  simpa [bits] using h

private theorem bits_total (n : ℕ) : bits (univ : Finset (Fin n)) + 1 = 2 ^ n := by
  induction n
  · simp [bits]
  · rename_i n ih
    simp only [bits, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, pow_succ] at *
    omega

private theorem cut_first_iff {q k : ℕ} (s : Finset (Fin (q + 1))) (hs : s.card = k)
    (hk : k < q) : 2 ^ q ≤ bits s + 1 ↔ Fin.last q ∈ s := by
  let j := Fin.last q
  let u := (univ : Finset (Fin (q + 1))).erase j
  have htotal := bits_total (q + 1)
  rw [pow_succ] at htotal
  have he : bits u + 2 ^ q = bits (univ : Finset (Fin (q + 1))) := sum_erase_add _ _ (mem_univ j)
  constructor
  · intro hb
    by_contra hj
    have hsub : s ⊆ u := fun z hz => mem_erase.mpr ⟨fun e => hj (show j ∈ s from e ▸ hz), mem_univ z⟩
    have hle : bits s ≤ bits u := sum_le_sum_of_subset_of_nonneg hsub (by simp)
    have eqs : s = u := bits_injective _ (by omega)
    rw [eqs] at hs
    have hc : u.card = q := by simp [u]
    omega
  · intro hj
    have hle : 2 ^ q ≤ bits s := single_le_sum (f := fun i : Fin (q + 1) => 2 ^ i.val) (by simp) hj
    omega

private theorem cut_start {q k : ℕ} (hk : 0 < k) (hu : k < q) :
    cut q k 1 = q.choose (k - 1) := by
  have h := card_filter_powersetCard_subset ({Fin.last q} : Finset _) univ k (subset_univ _) (by simpa)
  unfold cut teams
  convert h using 1
  · congr 1
    apply filter_congr
    intro s hs
    simpa using cut_first_iff s (mem_powersetCard.mp hs).2 hu
  · simp

private theorem cut_end (q k : ℕ) : cut q k (2 ^ q + 1) = (q + 1).choose k := by
  simp [cut, teams, show ∀ s : Finset (Fin (q + 1)), 2 ^ q ≤ bits s + (2 ^ q + 1) by intro s; omega]

private theorem cut_step (q k t : ℕ) : cut q k (t + 1) ≤ cut q k t + 1 := by
  let S := teams (q + 1) k
  let old := S.filter (fun s => 2 ^ q ≤ bits s + t)
  let new := S.filter (fun s => 2 ^ q ≤ bits s + (t + 1))
  have h : (new \ old).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    apply bits_injective (q + 1)
    simp [new, old] at ha hb
    grind
  change new.card ≤ old.card + 1
  have he := card_sdiff_add_card_inter new old
  have hi := card_le_card (inter_subset_right (s₁ := new) (s₂ := old))
  omega

private theorem discrete_range (f : ℕ → ℕ) (step : ∀ t, f (t + 1) ≤ f t + 1)
    (b m : ℕ) (lo : f 0 ≤ m) (hi : m ≤ f b) : ∃ t, f t = m := by
  induction b
  · exact ⟨0, le_antisymm lo hi⟩
  · rename_i b ih
    by_cases hb : m ≤ f b
    · exact ih hb
    · exact ⟨b + 1, by have := step b; omega⟩

private theorem cut_range {q k m : ℕ} (hn : 4 ≤ q + 1) (hk : q + 1 < 2 * k)
    (hu : k ≤ q + 1 - 2) (hl : q.choose (k - 1) ≤ m) (hm : m ≤ (q + 1).choose k) :
    ∃ t, 1 ≤ t ∧ cut q k t = m := by
  obtain ⟨t, he⟩ := discrete_range (fun t => cut q k (t + 1)) (fun t => cut_step q k (t + 1))
    (2 ^ q) m (by simpa [cut_start (by omega : 0 < k) (by omega : k < q)] using hl)
    (by simpa [cut_end] using hm)
  exact ⟨t + 1, by omega, he⟩

private theorem weight_sum {n : ℕ} (k t : ℕ) (s : Finset (Fin n)) :
    (∑ i ∈ s, weights n k t i) = (2 * k - n) * bits s + 2 * t * s.card := by
  simp [weights, bits, sum_add_distrib, ← mul_sum, Nat.mul_comm s.card]

private theorem weights_admissible {n k t : ℕ} (hn : 4 ≤ n) (hk : n < 2 * k)
    (hu : k ≤ n - 2) (ht : 1 ≤ t) :
    Admissible (fun i => (weights n k t i : ℝ)) := by
  constructor
  · intro i
    have : 0 < weights n k t i := by unfold weights; omega
    exact Nat.cast_pos.mpr this
  · intro i
    simp only [← Nat.cast_sum, Nat.cast_le]
    have he := sum_erase_add (f := weights n k t) (s := univ) (mem_univ i)
    rw [weight_sum k t univ, card_univ, Fintype.card_fin] at he
    have hb := bits_total n
    have hp : 2 ^ (i.val + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) i.isLt
    have hp' := Nat.mul_le_mul_left (2 * k - n) hp
    rw [← hb, Nat.mul_add, Nat.mul_one, pow_succ, ← Nat.mul_assoc] at hp'
    have hd : 2 * k - n ≤ n - 2 := by omega
    have off : n - 2 ≤ 2 * t * (n - 2) := Nat.le_mul_of_pos_left _ (by omega)
    have hs : 2 * t * n = 2 * t * (n - 2) + 2 * t * 2 := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 2 ≤ n)]
    change (2 * k - n) * 2 ^ i.val + 2 * t ≤ _
    change _ + ((2 * k - n) * 2 ^ i.val + 2 * t) = _ at he
    omega

private theorem margin {n k t : ℕ} (hk : n < 2 * k) (s : Finset (Fin n)) (hs : s.card = k) :
    score (fun i => (weights n k t i : ℝ)) s - score (fun i => (weights n k t i : ℝ)) sᶜ =
    (2 * k - n : ℕ) * (2 * (bits s : ℝ) + 2 * t + 1 - (2 : ℝ) ^ n) := by
  have ht := sum_compl_add_sum s (fun i => (weights n k t i : ℝ))
  change score _ sᶜ + score _ s = score _ univ at ht
  have H : (bits (univ : Finset (Fin n)) : ℝ) + 1 = (2 : ℝ) ^ n := by exact_mod_cast bits_total n
  have D : ((2 * k - n : ℕ) : ℝ) = 2 * (k : ℝ) - n := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [show score (fun i => (weights n k t i : ℝ)) sᶜ = score (fun i => (weights n k t i : ℝ)) univ - score (fun i => (weights n k t i : ℝ)) s by linarith]
  simp only [score, ← Nat.cast_sum, weight_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, card_univ, Fintype.card_fin, hs]
  rw [D, ← H]
  ring

/-- The integer witnesses have no drawn match at the prescribed team size. -/
theorem weights_no_ties {n k t : ℕ} (hn : 0 < n) (hk : n < 2 * k)
    (s : Finset (Fin n)) (hs : s.card = k) :
    score (fun i => (weights n k t i : ℝ)) s ≠ score (fun i => (weights n k t i : ℝ)) sᶜ := by
  obtain _ | q := n
  · omega
  apply sub_ne_zero.mp
  rw [margin hk s hs]
  apply mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  intro h
  rw [pow_succ] at h
  have he : (2 : ℝ) * bits s + 2 * t + 1 = 2 ^ q * 2 := by linarith
  have : 2 * bits s + 2 * t + 1 = 2 ^ q * 2 := by exact_mod_cast he
  omega

private theorem weights_count {q k t : ℕ} (hk : q + 1 < 2 * k) :
    count k (fun i => (weights (q + 1) k t i : ℝ)) = cut q k t := by
  unfold count cut
  congr 1
  apply filter_congr
  intro s hs
  have D : (0 : ℝ) < ((2 * k - (q + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← sub_nonneg, margin hk s (mem_powersetCard.mp hs).2, mul_nonneg_iff_of_pos_left D, sub_nonneg, pow_succ]
  exact_mod_cast (show 2 ^ q * 2 ≤ 2 * bits s + 2 * t + 1 ↔ 2 ^ q ≤ bits s + t by omega)

/-- Every count in the interval has an explicit family of positive integer witnesses. -/
theorem strict_spectrum {n k m : ℕ} (hn : 4 ≤ n) (hk : n < 2 * k) (hu : k ≤ n - 2)
    (hl : (n - 1).choose (k - 1) ≤ m) (hm : m ≤ n.choose k) :
    ∃ t, 1 ≤ t ∧ Admissible (fun i => (weights n k t i : ℝ)) ∧
      count k (fun i => (weights n k t i : ℝ)) = m := by
  obtain _ | q := n
  · omega
  obtain ⟨t, ht, he⟩ := cut_range hn hk hu (by simpa using hl) hm
  exact ⟨t, ht, weights_admissible hn hk hu ht, (weights_count hk).trans he⟩

noncomputable def losses {n : ℕ} (k : ℕ) (a : Fin n → ℝ) : Finset (Finset (Fin n)) :=
  (teams n k).filter fun s => score a s < score a sᶜ

private theorem tally {n : ℕ} (k : ℕ) (a : Fin n → ℝ) :
    count k a + (losses k a).card = n.choose k := by
  have h := card_filter_add_card_filter_not (s := teams n k) (p := fun s => score a sᶜ ≤ score a s)
  simpa [count, losses, teams] using h

/-- The sharp numerical bounds, using Bogdanov's intersecting-family argument. -/
theorem bounds {n k : ℕ} (hn : 4 ≤ n) (hk : n ≤ 2 * k) (hu : k ≤ n - 2)
    (a : Fin n → ℝ) (ha : Admissible a) :
    (n - 1).choose (k - 1) ≤ count k a ∧ count k a ≤ n.choose k := by
  -- Complements of losing teams are intersecting strict winners.
  let F := (losses k a).image (fun s => sᶜ)
  have sized : (F : Set (Finset (Fin n))).Sized (n - k) := by
    intro u hu'
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hu'
    have cs := (mem_powersetCard.mp (mem_filter.mp hs).1).2
    simp [card_compl, cs]
  have inters : (F : Set (Finset (Fin n))).Intersecting := by
    intro u hu' v hv' hd
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hu'
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hv'
    have ls := (mem_filter.mp hs).2
    have lt' := (mem_filter.mp ht).2
    have union_le : score a (sᶜ ∪ tᶜ) ≤ score a univ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (ha.1 i).le)
    have add := sum_union (f := a) hd
    have ts := sum_compl_add_sum s a
    have tt := sum_compl_add_sum t a
    unfold score at *
    linarith
  have he := Finset.erdos_ko_rado inters sized (by omega)
  have hc : F.card = (losses k a).card := card_image_of_injective _ compl_injective
  rw [hc, Nat.choose_symm_of_eq_add (show n - 1 = (n - k - 1) + k by omega)] at he
  have hsum := Nat.choose_succ_left (n - 1) k (by omega)
  rw [show n - 1 + 1 = n by omega] at hsum
  have ht := tally k a
  omega

/-- The precise range for strict numerical majorities, including all admissible odd cases. -/
theorem exact_range {n k m : ℕ} (hn : 4 ≤ n) (hk : n < 2 * k) (hu : k ≤ n - 2) :
    (∃ a : Fin n → ℝ, Admissible a ∧ count k a = m) ↔
    (n - 1).choose (k - 1) ≤ m ∧ m ≤ n.choose k := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact bounds hn hk.le hu a ha
  · rintro ⟨hl, hm⟩
    obtain ⟨t, _, ha, he⟩ := strict_spectrum hn hk hu hl hm
    exact ⟨_, ha, he⟩

/-- The question asked in the author's follow-up comment. -/
theorem odd_player_answer {n k m : ℕ} (hn : 4 ≤ n) (ho : Odd n) (hk : n ≤ 2 * k) (hu : k ≤ n - 2) :
    (∃ a : Fin n → ℝ, Admissible a ∧ count k a = m) ↔
    (n - 1).choose (k - 1) ≤ m ∧ m ≤ n.choose k := by
  obtain ⟨d, hd⟩ := ho
  exact exact_range hn (by omega) hu

private theorem second_loss {n k : ℕ} (hn : n = 2 * k) (hk : 3 ≤ k) (a : Fin n → ℝ)
    {s : Finset (Fin n)} (hs : s ∈ losses k a) : ∃ u ∈ losses k a, u ≠ s := by
  obtain ⟨hcard, hlose⟩ := mem_filter.mp hs
  have cs := (mem_powersetCard.mp hcard).2
  have cc : sᶜ.card = k := by simp [card_compl, cs, hn]; omega
  -- Exchange the strongest member of the losing side with the weakest opponent.
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image a (card_pos.mp (by omega))
  obtain ⟨j, hj, hmin⟩ := sᶜ.exists_min_image a (card_pos.mp (by omega))
  have hj' : j ∉ s := mem_compl.mp hj
  have hj'' : j ∉ s.erase i := fun h => hj' (mem_of_mem_erase h)
  let u := insert j (s.erase i)
  have hu : u.card = k := by simp [u, hj'', card_erase_of_mem hi, cs]; omega
  have hne : u ≠ s := fun he => hj' (he ▸ (show j ∈ u from mem_insert_self _ _))
  refine ⟨u, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hu⟩, ?_⟩, hne⟩
  have ha : score a s ≤ (k : ℝ) * a i := by simpa [score, cs, nsmul_eq_mul] using s.sum_le_card_nsmul a (a i) hmax
  have hb : (k : ℝ) * a j ≤ score a sᶜ := by simpa [score, cc, nsmul_eq_mul] using sᶜ.card_nsmul_le_sum a (a j) hmin
  have hswap : score a u + a i = score a s + a j := by simp only [u, score, sum_insert hj'']; linarith [sum_erase_add s a hi]
  have htotal : score a uᶜ + score a u = score a sᶜ + score a s := (sum_compl_add_sum u a).trans (sum_compl_add_sum s a).symm
  by_contra! hbad
  have hd : 0 < a j - a i := by linarith
  have hkr : (2 : ℝ) < k := by exact_mod_cast (show 2 < k by omega)
  nlinarith [mul_pos (sub_pos.mpr hkr) hd]

/-- For equal team sizes of at least three, exactly one losing team is impossible. -/
theorem balanced_missing {n k : ℕ} (hn : n = 2 * k) (hk : 3 ≤ k) (a : Fin n → ℝ) :
    count k a ≠ n.choose k - 1 := by
  intro he
  have hp : 0 < n.choose k := Nat.choose_pos (by omega)
  have ht := tally k a
  obtain ⟨s, hs, uniq⟩ := card_eq_one_iff_existsUnique.mp (show (losses k a).card = 1 by omega)
  obtain ⟨u, hu, ne⟩ := second_loss hn hk a hs
  exact ne (uniq u hu)

private theorem balanced_gap {n k : ℕ} (hn : 6 ≤ n) (h : n = 2 * k) :
    ¬ NoGaps n k := by
  intro hall
  have hk : 3 ≤ k := by omega
  have hp : 0 < (n - 1).choose k := Nat.choose_pos (by omega)
  have hsum := Nat.choose_succ_left (n - 1) k (by omega)
  rw [show n - 1 + 1 = n by omega] at hsum
  obtain ⟨a, _, ha⟩ := hall (n.choose k - 1) (by omega) (by omega)
  exact balanced_missing h hk a ha

private def natCount {n : ℕ} (k : ℕ) (a : Fin n → ℕ) : ℕ :=
  ((teams n k).filter fun s => ∑ i ∈ sᶜ, a i ≤ ∑ i ∈ s, a i).card

private theorem natural_witness {n k m : ℕ} (a : Fin n → ℕ) (hp : ∀ i, 0 < a i)
    (ha : ∀ i, a i ≤ ∑ j ∈ univ.erase i, a j) (hm : natCount k a = m) :
    ∃ b : Fin n → ℝ, Admissible b ∧ count k b = m := by
  refine ⟨fun i => a i, ⟨fun i => Nat.cast_pos.mpr (hp i), ?_⟩, ?_⟩
  · intro i
    simpa only [← Nat.cast_sum, Nat.cast_le] using ha i
  · simpa only [count, score, ← Nat.cast_sum, Nat.cast_le, natCount] using hm

private theorem four_players : NoGaps 4 2 := by
  intro m hl hu
  norm_num [Nat.choose] at hl hu
  interval_cases m
  · exact natural_witness ![1, 2, 3, 5] (by decide) (by decide) (by decide)
  · exact natural_witness ![1, 2, 3, 4] (by decide) (by decide) (by decide)
  · exact natural_witness ![1, 1, 2, 2] (by decide) (by decide) (by decide)
  · exact natural_witness ![1, 1, 1, 1] (by decide) (by decide) (by decide)

/-- Both endpoints are attained for every allowed team size, including balanced teams. -/
theorem endpoints {n k : ℕ} (hn : 4 ≤ n) (hk : n ≤ 2 * k) (hu : k ≤ n - 2) :
    (∃ a : Fin n → ℝ, Admissible a ∧ count k a = (n - 1).choose (k - 1)) ∧
    (∃ a : Fin n → ℝ, Admissible a ∧ count k a = n.choose k) := by
  let j : Fin n := ⟨0, by omega⟩
  let a : Fin n → ℝ := fun i => 1 + if i = j then (n : ℝ) - 2 else 0
  have sum_a (s : Finset (Fin n)) : score a s = s.card + if j ∈ s then (n : ℝ) - 2 else 0 := by simp [score, a, sum_add_distrib]
  have nr : (4 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · refine ⟨a, ⟨?_, ?_⟩, ?_⟩
    · intro i
      dsimp [a]
      split_ifs <;> linarith
    · intro i
      change a i ≤ score a (univ.erase i)
      simp [sum_a, a]
      split_ifs <;> push_cast [Nat.cast_sub (by omega : 1 ≤ n)] <;> linarith
    · have hc := card_filter_powersetCard_subset ({j} : Finset _) univ k (subset_univ _) (by simp; omega)
      unfold count teams
      convert hc using 1
      · congr 1
        apply filter_congr
        intro s hs
        have sk := (mem_powersetCard.mp hs).2
        have kn : k ≤ n := by omega
        have kr : (k : ℝ) + 2 ≤ n := by exact_mod_cast (show k + 2 ≤ n by omega)
        have kp : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        simp only [sum_a, card_compl, Fintype.card_fin, sk, Nat.cast_sub kn, mem_compl, singleton_subset_iff]
        by_cases hx : j ∈ s <;> simp [hx] <;> linarith
      · simp
  · refine ⟨fun _ => 1, ⟨by simp, ?_⟩, ?_⟩
    · intro i
      simp
      exact_mod_cast (show 1 ≤ n - 1 by omega)
    · have win (s : Finset (Fin n)) (hs : s ∈ teams n k) : score (fun _ => 1) sᶜ ≤ score (fun _ => 1) s := by
        have c := (mem_powersetCard.mp hs).2
        simp [score, card_compl, c]
        omega
      rw [count, filter_eq_self.mpr win]
      simp [teams]

/-- Classification for every team size allowed in the original question. -/
theorem gap_free_iff {n k : ℕ} (hn : 4 ≤ n) (hk : n ≤ 2 * k) (hu : k ≤ n - 2) :
    NoGaps n k ↔ n < 2 * k ∨ n = 4 := by
  constructor
  · intro h
    by_contra! bad
    exact balanced_gap (by omega) (by omega) h
  · rintro (h | rfl)
    · intro m hl hm
      obtain ⟨t, _, ha, he⟩ := strict_spectrum hn h hu hl hm
      exact ⟨_, ha, he⟩
    · have : k = 2 := by omega
      simpa [this] using four_players

end WinningTeams
