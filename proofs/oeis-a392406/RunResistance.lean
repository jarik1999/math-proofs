import RunResistance.Dynamics

namespace RunResistance
open OMA.S_oeis_a392406

def NeverStops (s : Word) : Prop := ∀ k : ℕ, ¬ stoppingCriterion (extend^[k] s)

theorem never_extend {s : Word} (h : NeverStops s) : NeverStops (extend s) := by
  intro k
  simpa [Function.iterate_succ_apply] using h (k+1)

theorem never_copies {s : Word} {z : ℤ} (h : NeverStops s) (t : ℕ)
    (heq : ∀ i < t, (resistance (s ++ List.replicate i z) : ℤ) = z) :
    NeverStops (s ++ List.replicate t z) := by
  induction t
  case zero => simpa using h
  case succ t ih =>
    have hn := never_extend (ih (fun i hi => heq i (by omega)))
    simpa [extend, heq t (by omega), List.replicate_succ', List.append_assoc] using hn

theorem scan_copies (z : ℤ) (r t : ℕ) : scan z r (List.replicate t z) = [(↑(r+t) : ℤ)] := by
  induction t generalizing r
  case zero => simp [scan]
  case succ t ih =>
    simp [List.replicate_succ, scan, ih]
    omega

theorem change_exists {s : Word} {z : ℤ} (h : NeverStops s) (hz : s.getLast? = some z) :
    ∃ t : ℕ, (resistance (s ++ List.replicate t z) : ℤ) ≠ z := by
  by_contra! heq
  have hne : s ≠ [] := by grind
  obtain ⟨q,y,r,hr,hy,hc⟩ := context s hne
  have hyz : y = z := by grind
  subst y
  let t := (q.getLastD 0).natAbs + 2
  have nt := never_copies h t (fun i _ => heq i)
  apply nt 0
  change stoppingCriterion (s ++ List.replicate t z)
  refine ⟨by simp [t]; omega, ?_, ?_⟩
  · simp [heq, t, List.getLast?_replicate]
  · rw [hc, scan_copies]
    rcases List.eq_nil_or_concat' q with rfl | ⟨q',a,rfl⟩
    · left
      simp
    · right
      refine ⟨q', a, (↑(r+t) : ℤ), by simp, ?_⟩
      simp [t]
      linarith [le_abs_self a]

theorem first_change {s : Word} {z : ℤ} (h : NeverStops s) (hz : s.getLast? = some z) :
    ∃ t : ℕ, (resistance (s ++ List.replicate t z) : ℤ) ≠ z ∧
      (∀ i < t, (resistance (s ++ List.replicate i z) : ℤ) = z) ∧
      NeverStops (s ++ List.replicate t z) := by
  classical
  let ex := change_exists h hz
  have hm : ∀ i < Nat.find ex, (resistance (s ++ List.replicate i z) : ℤ) = z :=
    fun i hi => not_ne_iff.mp (Nat.find_min ex hi)
  exact ⟨_, Nat.find_spec ex, hm, never_copies h _ hm⟩

structure Boundary (s : Word) : Prop where
  length : 1 < s.length
  different : s.getLast? ≠ some (resistance s : ℤ)
  never : NeverStops s

theorem start_boundary {s : Word} (h : NeverStops s) : ∃ u, Boundary u := by
  let t := extend (extend s)
  let z : ℤ := resistance (extend s)
  have hz : t.getLast? = some z := by simp [t, z, extend]
  obtain ⟨i,hi,_,hn⟩ := first_change (never_extend (never_extend h)) hz
  refine ⟨t ++ List.replicate i z, ⟨by simp [t, extend]; omega, ?_, hn⟩⟩
  cases i <;> simpa [List.getLast?_replicate, hz, eq_comm] using hi

theorem next_boundary {s : Word} (h : Boundary s) :
    ∃ (d : ℕ) (u : Word), Change (runLengths s) d ∧
      runLengths u = runLengths s ++ [(d : ℤ)] ∧ Boundary u := by
  let x : ℤ := resistance s
  let a := s ++ [x]
  have hn : NeverStops a := never_extend h.never
  obtain ⟨t,ht,hm,hn'⟩ := first_change hn (z := x) (by simp [a])
  have lengths (i : ℕ) : runLengths (a ++ List.replicate i x) =
          runLengths s ++ [(↑(i+1) : ℤ)] := by
    rw [show a ++ List.replicate i x = s ++ x :: List.replicate i x by simp [a]]
    rw [encode_cut s x _ h.different, encode_cons, scan_copies]
    simp [add_comm]
  have level (i : ℕ) : resistance (a ++ List.replicate i x) =
      1 + resistance (runLengths s ++ [(↑(i+1) : ℤ)]) := by
    rw [res_long _ (by have := h.length; simp [a]; omega), lengths]
  have hx : x = 1 + (resistance (runLengths s) : ℤ) := by
    dsimp only [x]
    exact_mod_cast res_long s h.length
  refine ⟨t+1, a ++ List.replicate t x, ⟨by omega, ?_, ?_⟩, lengths t, ⟨?_, ?_, hn'⟩⟩
  · intro i hi hit
    have he := hm (i-1) (by omega)
    rw [level, hx, show i-1+1 = i by omega] at he
    omega
  · rw [level, hx] at ht
    omega
  · have := h.length
    simp [a]; omega
  · have ha : a.getLast? = some x := by simp [a]
    cases t <;> simpa [ha, List.getLast?_replicate, eq_comm] using ht

theorem arbitrary_path {s : Word} (h : Boundary s) (n : ℕ) :
    ∃ w : List ℕ, w.length = n ∧ Follows (runLengths s) w := by
  induction n generalizing s
  case zero => exact ⟨[], rfl, .nil _⟩
  case succ n ih =>
    obtain ⟨d,u,hc,he,hu⟩ := next_boundary h
    obtain ⟨w,hw,hf⟩ := ih hu
    exact ⟨d::w, by simp [hw], .cons hc (he ▸ hf)⟩

/-- Every nonempty integer seed reaches Faye's stopping criterion. -/
theorem termination : ∀ seed : List ℤ, seed ≠ [] →
    ∃ k : ℕ, stoppingCriterion (extend^[k] seed) := by
  intro seed _
  by_contra! h
  obtain ⟨s,hs⟩ := start_boundary h
  obtain ⟨w,hw,hf⟩ := arbitrary_path hs 16
  exact no_sixteen hw hf

theorem stable_resistance {s : Word} (h : stoppingCriterion s) (n : ℕ) :
    resistance (s ++ List.replicate n (resistance s : ℤ)) = resistance s := by
  obtain ⟨hlen, he, hpat⟩ := h
  obtain ⟨q,z,r,hr,hz,hc⟩ := context s (by rintro rfl; simp at hlen)
  have hzr : z = (resistance s : ℤ) := by grind
  rw [← hzr]
  have hbase : runLengths s = q ++ [(r : ℤ)] := by simpa [scan] using hc []
  rw [res_long (s ++ _) (by simp; omega), res_long s hlen, hc, scan_copies, hbase]
  congr 1
  rw [hbase] at hpat
  rcases hpat with hsingle | ⟨p,a,b,hab,hle⟩
  · have hq : q = [] := by simpa using hsingle
    simp [hq, resistance.eq_def]
  · have hsame : q = p ++ [a] ∧ (r : ℤ) = b :=
      List.append_singleton_inj.mp (by simpa using hab : q ++ [(r : ℤ)] = (p ++ [a]) ++ [b])
    rw [hsame.1]
    apply generic_trial <;> omega

/-- Once the criterion holds, every subsequent entry equals the current resistance. -/
theorem stable_tail {s : Word} (h : stoppingCriterion s) (n : ℕ) :
    extend^[n] s = s ++ List.replicate n (resistance s : ℤ) := by
  induction n
  case zero => simp
  case succ n ih =>
    rw [Function.iterate_succ_apply', ih, extend, stable_resistance h, List.replicate_succ']
    simp

theorem eventually_constant (seed : Word) (hne : seed ≠ []) :
    ∃ k : ℕ, ∃ c : ℤ, ∀ n : ℕ, extend^[k+n] seed = extend^[k] seed ++ List.replicate n c := by
  obtain ⟨k,hk⟩ := termination seed hne
  exact ⟨k, _, fun n => by rw [Nat.add_comm, Function.iterate_add_apply, stable_tail hk]⟩

end RunResistance
