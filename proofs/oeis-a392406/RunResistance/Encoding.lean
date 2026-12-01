import RunResistance.Source

namespace RunResistance

open OMA.S_oeis_a392406

abbrev Word := List ℤ

/-- Encode a suffix while a run of length r and value z is still open. -/
def scan (z : ℤ) (r : ℕ) : Word → Word
  | [] => [r]
  | x :: w => if x = z then scan z (r + 1) w else (r : ℤ) :: scan x 1 w

theorem encode_replicate (z : ℤ) (r : ℕ) (hr : 0 < r) :
    runLengths (List.replicate r z) = [r] := by
  rw [runLengths, List.splitBy_of_isChain]
  all_goals simp [Nat.ne_of_gt hr, List.isChain_replicate_of_rel]

theorem encode_cut (s : Word) (x : ℤ) (w : Word) (h : s.getLast? ≠ some x) :
    runLengths (s ++ x :: w) = runLengths s ++ runLengths (x :: w) := by
  unfold runLengths
  rw [List.splitBy_append_cons, List.map_append]
  grind

theorem encode_scan (z : ℤ) (r : ℕ) (hr : 0 < r) (w : Word) :
    runLengths (List.replicate r z ++ w) = scan z r w := by
  induction w generalizing z r
  case nil => simp [scan, encode_replicate z r hr]
  case cons x w ih =>
    by_cases h : x = z
    · subst x
      simpa [scan, List.replicate_succ', List.append_assoc] using ih z (r+1) (by omega)
    · rw [encode_cut]
      · simpa [scan, h, encode_replicate z r hr] using congrArg (List.cons (r : ℤ)) (ih x 1 (by decide))
      · simp [List.getLast?_replicate, Nat.ne_of_gt hr, Ne.symm h]

theorem encode_cons (x : ℤ) (w : Word) : runLengths (x :: w) = scan x 1 w :=
  encode_scan x 1 (by decide) w

/-- The incomplete last run is the only part of a prefix that a suffix can change. -/
theorem context (p : Word) (hp : p ≠ []) :
    ∃ (q : Word) (z : ℤ) (r : ℕ), 0 < r ∧ p.getLast? = some z ∧
      ∀ w : Word, runLengths (p ++ w) = q ++ scan z r w := by
  induction p using List.reverseRecOn
  case nil => contradiction
  case append_singleton p x ih =>
    by_cases h : p = []
    · subst p
      exact ⟨[], x, 1, by decide, rfl, fun w => encode_cons x w⟩
    · obtain ⟨q,z,r,hr,_,hh⟩ := ih h
      by_cases hx : x = z
      · subst z
        exact ⟨q, x, r+1, by omega, by simp, fun w => by simpa [scan] using hh (x :: w)⟩
      · exact ⟨q ++ [(r : ℤ)], x, 1, by decide, by simp, fun w => by
          simpa [scan, hx] using hh (x :: w)⟩

theorem res_long (s : Word) (h : 1 < s.length) :
    resistance s = 1 + resistance (runLengths s) := by
  rw [resistance, if_pos h]

theorem scan_map (f : ℤ → ℤ) (hf : Function.Injective f) (w : Word) (z : ℤ) (r : ℕ) :
    scan (f z) r (w.map f) = scan z r w := by
  induction w generalizing z r
  case nil => rfl
  case cons x w ih => simp [scan, hf.eq_iff, ih]

theorem res_map (f : ℤ → ℤ) (hf : Function.Injective f) (w : Word) :
    resistance (w.map f) = resistance w := by
  cases w with
  | nil => rfl
  | cons x w =>
    simp only [List.map_cons, resistance.eq_def (f x :: w.map f), resistance.eq_def (x :: w), List.length_cons, List.length_map, encode_cons, scan_map f hf]

theorem scan_bound (w : Word) (z : ℤ) (r : ℕ) (v : ℤ) (hv : v ∈ scan z r w) :
    v ≤ (r : ℤ) + w.length := by
  induction w generalizing z r
  case nil => simpa [scan] using le_of_eq (by simpa [scan] using hv : v = (r : ℤ))
  case cons x w ih =>
    by_cases h : x = z
    · have := ih z (r+1) (by simpa [scan, h] using hv)
      simp at *
      omega
    · simp only [scan, if_neg h, List.mem_cons] at hv
      rcases hv with he | hm
      · simp [he]
        omega
      · have := ih x 1 hm
        simp at *
        omega

/-- Exchange two adjacent integer intervals without changing equality of labels. -/
def relabel (a b n : ℕ) (x : ℤ) : ℤ :=
  if x < a then x else if x < b then x+n else if x < (b : ℤ)+n then a+(x-b) else x

theorem relabel_inj {a b n : ℕ} (h : a ≤ b) : Function.Injective (relabel a b n) := by
  intro x y
  unfold relabel
  split_ifs <;> omega

theorem scan_clip (a b n : ℕ) (hab : a ≤ b) (z : ℤ) (i : ℕ) (w : Word)
    (hw : i + w.length < n) (ha : w.length < a) :
    (scan z (b+i) w).map (relabel a b n) = scan z (a+i) w := by
  induction w generalizing z i
  case nil =>
    simp [scan, relabel]
    split_ifs <;> omega
  case cons x w ih =>
    by_cases hz : x = z
    · simpa [scan, hz, Nat.add_assoc] using ih z (i+1) (by simp at hw; omega) (by simp at ha; omega)
    · simp only [scan, if_neg hz, List.map_cons, List.cons.injEq]
      constructor
      · simp [relabel]
        split_ifs <;> omega
      · apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
        intro v hv
        have := scan_bound w x 1 v hv
        simp [relabel, show v < (a : ℤ) by simp at ha; omega]

end RunResistance
