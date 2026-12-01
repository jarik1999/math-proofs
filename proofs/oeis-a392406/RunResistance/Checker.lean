import RunResistance.Encoding

namespace RunResistance
open OMA.S_oeis_a392406

/-- Two suffixes whose resistances must be equal or different after a common prefix. -/
structure Test where
  left : Word
  right : Word
  same : Bool
deriving DecidableEq, Repr

def Test.map (g : Word → Word) (t : Test) : Test := ⟨g t.left, g t.right, t.same⟩

def Fits (cs : List Test) (f : Word → ℕ) : Prop :=
  ∀ t ∈ cs, (f t.left = f t.right ↔ t.same = true)

def queries (cs : List Test) : List Word := cs.flatMap fun t => [t.left, t.right]

def heads (cs : List Test) : List (Option ℤ) :=
  (none :: (queries cs).map List.head?).eraseDups

def width : List Test → ℕ
  | [] => 0
  | t :: ts => max (max t.left.length t.right.length) (width ts)

/-- With no matching first symbol, any label distinct from the head works. -/
def step (z : Option ℤ) (r : ℕ) (w : Word) : Word :=
  scan (z.getD (w.headD 0 + 1)) r w

def coherent (cs : List Test) : Bool :=
  cs.all fun t => t.same || (t.left != t.right && !(cs.any fun u => u.same &&
    ((u.left == t.left && u.right == t.right) || (u.left == t.right && u.right == t.left))))

def encode : Word → Word
  | [] => []
  | z :: w => scan z 1 w

/-- A bounded evaluation. The checker treats an exhausted budget as unknown. -/
def eval : ℕ → Word → Option ℕ
  | 0, _ => none
  | fuel+1, w => if 1 < w.length then (eval fuel (encode w)).map (1 + ·) else some 0

def small (cs : List Test) (f : Word → Option ℕ) : Bool :=
  cs.all fun t => match f t.left, f t.right with
    | some a, some b => (a == b) == t.same
    | _, _ => true

def one (z : Option ℤ) (w : Word) : Option ℕ :=
  if w.isEmpty then some 0 else (eval 20 (step z 1 w)).map (1 + ·)

def prune (cs : List Test) : List Test :=
  (cs.filter fun t => !(t.same && t.left == t.right)).eraseDups

/-- False rules out every common prefix. True includes unresolved branches. -/
def possible : ℕ → List Test → Bool
  | 0, cs => coherent cs
  | d+1, cs => coherent cs && (small cs (eval 20) || (heads cs).any fun z =>
    small cs (one z) || (List.range (width cs + 1)).any fun i =>
      possible d (prune (cs.map (Test.map (step z (i+1))))))

theorem encode_eq (w : Word) : encode w = runLengths w := by
  cases w with
  | nil => rfl
  | cons z w => exact (encode_cons z w).symm

theorem fits_prune {cs : List Test} {f : Word → ℕ} (h : Fits cs f) : Fits (prune cs) f := by
  intro t ht
  exact h t (by simp [prune] at ht; exact ht.1)

theorem coherent_of_fits {cs : List Test} {f : Word → ℕ} (h : Fits cs f) :
    coherent cs = true := by
  simp only [coherent, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    bne_iff_ne, List.any_eq_false, beq_iff_eq]
  grind [Fits]

theorem eval_sound {n : ℕ} {w : Word} {v : ℕ} (h : eval n w = some v) :
    resistance w = v := by
  induction n generalizing w v
  case zero => simp [eval] at h
  case succ n ih =>
    by_cases hlen : 1 < w.length
    · obtain ⟨u,hu,he⟩ := (by simpa [eval, hlen, Option.map_eq_some_iff] using h :
          ∃ u, eval n (encode w) = some u ∧ 1 + u = v)
      simpa [res_long w hlen, ← encode_eq, ih hu] using he
    · simpa [resistance.eq_def w, hlen] using (by simpa [eval, hlen] using h : 0 = v)

theorem small_of_fits {cs : List Test} {f : Word → ℕ} {g : Word → Option ℕ}
    (h : Fits cs f) (hg : ∀ w ∈ queries cs, ∀ v, g w = some v → f w = v) :
    small cs g = true := by
  apply List.all_eq_true.mpr
  intro t ht
  have hl : t.left ∈ queries cs := by simp [queries]; exact ⟨t, ht, Or.inl rfl⟩
  have hr : t.right ∈ queries cs := by simp [queries]; exact ⟨t, ht, Or.inr rfl⟩
  cases ha : g t.left <;> cases hb : g t.right <;> simp
  grind [Fits]

theorem width_bound {w : Word} {cs : List Test} (h : w ∈ queries cs) :
    w.length ≤ width cs := by
  induction cs
  case nil => simp [queries] at h
  case cons t ts ih =>
    simp [queries] at h
    simp only [width, le_sup_iff]
    grind [queries]

theorem choose_head (cs : List Test) (z : ℤ) :
    ∃ o ∈ heads cs, ∀ w ∈ queries cs, ∀ r, step o r w = scan z r w := by
  by_cases h : some z ∈ (queries cs).map List.head?
  · exact ⟨some z, by simp [heads, h], fun _ _ _ => rfl⟩
  · refine ⟨none, by simp [heads], ?_⟩
    intro w hw r
    cases w with
    | nil => rfl
    | cons a w =>
      have ha : a ≠ z := by grind
      simp [step, scan, ha]

theorem bounded_branch (cs : List Test) (o : Option ℤ) (q : Word) (r : ℕ) (hr : 0 < r) :
    ∃ i < width cs + 1, ∃ q' : Word, ∀ w ∈ queries cs,
      resistance (q ++ step o r w) = resistance (q' ++ step o (i+1) w) := by
  by_cases h : r ≤ width cs + 1
  · exact ⟨r-1, by omega, q, fun w _ => by rw [show r-1+1 = r by omega]⟩
  · let a := width cs + 1
    let f := relabel a r a
    have har : a ≤ r := by dsimp [a]; omega
    refine ⟨width cs, by omega, q.map f, ?_⟩
    intro w hw
    have hw' : w.length < a := Nat.lt_succ_of_le (width_bound hw)
    have hs : (step o r w).map f = step o a w := by
      simpa [f, step] using scan_clip a r a har (o.getD (w.headD 0 + 1)) 0 w (by omega) hw'
    simpa only [List.map_append, hs] using (res_map f (relabel_inj har) (q ++ step o r w)).symm

theorem transfer {cs : List Test} {f g : Word → ℕ} (v : Word → Word)
    (hf : Fits cs f) (hv : ∀ w ∈ queries cs, f w = 1 + g (v w)) :
    Fits (cs.map (Test.map v)) g := by
  intro u hu
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
  have hl := hv t.left (by simp [queries]; exact ⟨t, ht, Or.inl rfl⟩)
  have hr := hv t.right (by simp [queries]; exact ⟨t, ht, Or.inr rfl⟩)
  simpa [Test.map, hl, hr] using hf t ht

theorem one_sound {o : Option ℤ} {z : ℤ} {w : Word} {v : ℕ}
    (hz : step o 1 w = scan z 1 w) (h : one o w = some v) : resistance (z :: w) = v := by
  cases w with
  | nil => simpa [resistance.eq_def, one] using h
  | cons a w =>
    obtain ⟨u,hu,he⟩ := (by simpa [one, Option.map_eq_some_iff] using h :
      ∃ u, eval 20 (step o 1 (a::w)) = some u ∧ 1 + u = v)
    rw [res_long _ (by simp), encode_cons, ← hz, eval_sound hu, he]

/-- Soundness is by induction on the number of permitted common encodings. -/
theorem possible_of_fits (d : ℕ) (p : Word) (cs : List Test)
    (h : Fits cs (fun w => resistance (p ++ w))) : possible d cs = true := by
  induction d generalizing p cs
  case zero => exact coherent_of_fits h
  case succ d ih =>
    simp only [possible, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.mem_range]
    refine ⟨coherent_of_fits h, ?_⟩
    by_cases hp : p = []
    · subst p
      exact Or.inl (small_of_fits h (fun _ _ _ e => eval_sound e))
    · obtain ⟨q,z,r,hr,hl,hc⟩ := context p hp
      obtain ⟨o,ho,hm⟩ := choose_head cs z
      refine Or.inr ⟨o, ho, ?_⟩
      by_cases hlong : 1 < p.length
      · obtain ⟨i,hi,q',hq⟩ := bounded_branch cs o q r hr
        refine Or.inr ⟨i, hi, ih q' _ (fits_prune (transfer _ h ?_))⟩
        intro w hw
        rw [res_long _ (by simp; omega), hc, ← hm w hw, hq w hw]
      · obtain ⟨a, rfl⟩ : ∃ a : ℤ, p = [a] := by
          exact List.length_eq_one_iff.mp (by have := List.length_pos_iff.mpr hp; omega)
        simp at hl
        subst a
        exact Or.inl (small_of_fits h (fun w hw _ e => one_sound (hm w hw 1) e))

end RunResistance
