import RunResistance.Patterns

namespace RunResistance
open OMA.S_oeis_a392406

/-- A run ends at its first length at which the resistance of the length word changes. -/
structure Change (p : Word) (n : ℕ) : Prop where
  pos : 0 < n
  before : ∀ i : ℕ, 0 < i → i < n → resistance (p ++ [(i : ℤ)]) = resistance p
  different : resistance (p ++ [(n : ℤ)]) ≠ resistance p

inductive Follows : Word → List ℕ → Prop
  | nil (p) : Follows p []
  | cons {p n ns} : Change p n → Follows (p ++ [(n : ℤ)]) ns → Follows p (n :: ns)

def admitted : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => ((admitted n).flatMap fun w => [1 :: w, 2 :: w]).filter fun w =>
      !(forbidden.any fun b => b.isPrefixOf w)

theorem twelve_empty : admitted 12 = [] := by decide +kernel

theorem follows_fits (p s : Word) (ns : List ℕ) (h : Follows (p ++ s) ns) :
    Fits (tests s ns) (fun w => resistance (p ++ w)) := by
  induction ns generalizing s
  case nil => simp [tests, Fits]
  case cons n ns ih =>
    cases h with
    | cons hc ht =>
      intro t hm
      simp only [tests, List.mem_cons, List.mem_append] at hm
      rcases hm with rfl | hm | hm
      · simpa [List.append_assoc, eq_comm] using hc.different
      · by_cases h2 : n = 2
        · subst n
          simp at hm
          subst t
          simpa [List.append_assoc, eq_comm] using hc.before 1 (by decide) (by decide)
        · simp [h2] at hm
      · exact ih _ (by simpa [List.append_assoc] using ht) t hm

theorem forbidden_impossible (p : Word) {b : List ℕ} (hb : b ∈ forbidden) :
    ¬ Follows p b := by
  intro h
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  have good := List.all_eq_true.mp all_valid c hc
  have hf := follows_fits p [] c.word (by simpa using h)
  have hs : Fits (chosen c) (fun w => resistance (p ++ w)) :=
    fun t ht => hf t (List.mem_filter.mp ht).1
  have yes := possible_of_fits c.depth p _ (fits_prune hs)
  simp [valid, yes] at good


theorem follows_prefix {p : Word} {a b : List ℕ} (h : Follows p (a ++ b)) : Follows p a := by
  induction a generalizing p
  case nil => exact .nil _
  case cons x xs ih =>
    cases h with
    | cons hc ht => exact .cons hc (ih ht)

theorem member_admitted {p : Word} {w : List ℕ} (h : Follows p w)
    (hsmall : ∀ n ∈ w, n = 1 ∨ n = 2) : w ∈ admitted w.length := by
  induction h
  case nil => simp [admitted]
  case cons p n ns hc ht ih =>
    simp only [List.length_cons, admitted, List.mem_filter, List.mem_flatMap]
    constructor
    · exact ⟨ns, ih (fun a ha => hsmall a (by simp [ha])), by
        rcases hsmall n (by simp) with rfl | rfl <;> simp⟩
    · simp only [Bool.not_eq_true', List.any_eq_false]
      intro b hb
      by_contra! hbad
      obtain ⟨l,hl⟩ := List.isPrefixOf_iff_prefix.mp hbad
      exact forbidden_impossible p hb (follows_prefix (hl ▸ Follows.cons hc ht : Follows p (b ++ l)))

theorem no_twelve {p : Word} {w : List ℕ} (hw : w.length = 12)
    (hsmall : ∀ n ∈ w, n = 1 ∨ n = 2) : ¬ Follows p w := by
  intro h
  have := member_admitted h hsmall
  simp [hw, twelve_empty] at this

end RunResistance
