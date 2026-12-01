import BinaryPathSpectra

/-! Recover the words with a prescribed characteristic polynomial by testing half-length prefixes. -/
namespace BinaryPathSpectra

open Matrix Polynomial

/-- Guessing the first half fixes the polynomial of the word with its first letter deleted. -/
noncomputable def prefixMinor (n : ℕ) (P : ℤ[X]) (pre : List Bool) : ℤ[X] :=
  let (a, c) := state (X : ℤ[X]) pre
  (c * P + (if n % 2 = 0 then 0 else a)) /ₘ a

/-- Test a single prefix, decoding at the fixed integer 3 and checking the resulting word. -/
noncomputable def tryPrefix (n : ℕ) (P : ℤ[X]) (pre : List Bool) : Option (List Bool) :=
  (decode 3 n (P.eval 3) ((prefixMinor n P pre).eval 3)).filter fun w =>
    decide (w.take (n / 2) = pre ∧ (state (X : ℤ[X]) w).1 = P)

private theorem cross_prefix {R : Type*} [CommRing R] (z : R) (pre tail : List Bool) :
    (state z pre).1 * (state z (pre ++ tail)).2 -
      (state z pre).2 * (state z (pre ++ tail)).1 = (state z tail).2 := by
  induction pre
  · simp [state]
  · rename_i b pre ih
    simp only [List.cons_append, state]
    linear_combination ih

private theorem degree_first (w : List Bool) :
    (state (X : ℤ[X]) w).1.degree = (w.length : WithBot ℕ) := by
  simp [state_charpoly]

private theorem monic_first (w : List Bool) : (state (X : ℤ[X]) w).1.Monic := by
  simpa only [state_charpoly] using (tridiagMat w).charpoly_monic

private theorem remainder_small (n : ℕ) (pre tail : List Bool)
    (hk : pre.length = n / 2) (hn : (pre ++ tail).length = n) :
    ((if n % 2 = 0 then 0 else (state (X : ℤ[X]) pre).1) - (state X tail).2).degree <
      (state (X : ℤ[X]) pre).1.degree := by
  cases tail
  · have hn0 : n = 0 := by simp at hn; omega
    simp [hn0, state, degree_first]
  · rename_i b t
    have hlen : pre.length + (t.length + 1) = n := by simpa using hn
    change ((if n % 2 = 0 then 0 else (state (X : ℤ[X]) pre).1) - (state X t).1).degree < _
    split
    · simpa only [zero_sub, degree_neg, degree_first, Nat.cast_lt] using (show t.length < pre.length by omega)
    · apply degree_sub_lt_left
      · simp only [degree_first, Nat.cast_inj]
        omega
      · exact (monic_first pre).ne_zero
      · rw [(monic_first pre).leadingCoeff, (monic_first t).leadingCoeff]

private theorem prefixMinor_correct (w : List Bool) :
    prefixMinor w.length (state (X : ℤ[X]) w).1 (w.take (w.length / 2)) =
      (state (X : ℤ[X]) w).2 := by
  let pre := w.take (w.length / 2)
  let tail := w.drop (w.length / 2)
  have splitw : pre ++ tail = w := List.take_append_drop ..
  have hk : pre.length = w.length / 2 := by simp [pre, Nat.div_le_self]
  have hn : (pre ++ tail).length = w.length := congrArg List.length splitw
  let e : ℤ[X] := if w.length % 2 = 0 then 0 else (state X pre).1
  change ((state X pre).2 * (state X w).1 + e) /ₘ (state X pre).1 = _
  refine (div_modByMonic_unique _ (e - (state X tail).2) (monic_first pre) ⟨?_, remainder_small _ pre tail hk hn⟩).1
  have h := cross_prefix (X : ℤ[X]) pre tail
  rw [splitw] at h
  linear_combination h

/-- Completeness and soundness for any proposed polynomial, attained or unattained. -/
theorem tryPrefix_eq_some_iff (n : ℕ) (P : ℤ[X]) (pre w : List Bool) :
    tryPrefix n P pre = some w ↔
      w.length = n ∧ w.take (n / 2) = pre ∧ (tridiagMat w).charpoly = P := by
  simp only [tryPrefix, Option.filter_eq_some_iff, decide_eq_true_eq, state_charpoly]
  constructor
  · rintro ⟨hd, hpre, hP⟩
    exact ⟨(state_of_decode hd).1, hpre, hP⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨?_, rfl, rfl⟩
    rw [← state_charpoly, prefixMinor_correct]
    simpa only [← eval_state] using decode_state (z := 3) (by decide) w

/-- All words with polynomial P, obtained from the binary prefixes of length floor(n/2). -/
noncomputable def recover (n : ℕ) (P : ℤ[X]) : Finset (List Bool) :=
  (Finset.univ : Finset (Fin (n / 2) → Bool)).biUnion fun b =>
    (tryPrefix n P (List.ofFn b)).toFinset

theorem mem_recover_iff (n : ℕ) (P : ℤ[X]) (w : List Bool) :
    w ∈ recover n P ↔ w.length = n ∧ (tridiagMat w).charpoly = P := by
  simp only [recover, Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset, Option.mem_def,
    tryPrefix_eq_some_iff]
  constructor
  · rintro ⟨b, h, _, hP⟩
    exact ⟨h, hP⟩
  · rintro ⟨rfl, hP⟩
    have hk : (w.take (w.length / 2)).length = w.length / 2 := by simp [Nat.div_le_self]
    refine ⟨fun i => (w.take (w.length / 2)).get (i.cast hk.symm), rfl, ?_, hP⟩
    exact (List.ofFn_get _).symm.trans (List.ofFn_congr hk _)

/-- Each of the binary half-prefixes can produce at most one matching word. -/
theorem card_recover_le (n : ℕ) (P : ℤ[X]) : (recover n P).card ≤ 2 ^ (n / 2) := by
  let candidates (b : Fin (n / 2) → Bool) := (tryPrefix n P (List.ofFn b)).toFinset
  have h (b : Fin (n / 2) → Bool) : (candidates b).card ≤ 1 := by
    cases h : tryPrefix n P (List.ofFn b) <;> simp [candidates, h]
  simpa [recover, candidates] using Finset.card_biUnion_le_card_mul Finset.univ candidates 1 (fun b _ => h b)

end BinaryPathSpectra
