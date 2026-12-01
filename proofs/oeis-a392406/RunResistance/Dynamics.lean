import RunResistance.Certificate

namespace RunResistance
open OMA.S_oeis_a392406

/-- All trials different from the last completed length have the same encoding. -/
theorem generic_trial (p : Word) (a x y : ℤ) (hx : a ≠ x) (hy : a ≠ y) :
    resistance ((p ++ [a]) ++ [x]) = resistance ((p ++ [a]) ++ [y]) := by
  rw [res_long _ (by simp), res_long ((p ++ [a]) ++ [y]) (by simp)]
  simp only [encode_cut (p ++ [a]) x [] (by simpa using hx),
    encode_cut (p ++ [a]) y [] (by simpa using hy), encode_cons, scan]

theorem large_copies {p : Word} {a d : ℕ} (h : Change (p ++ [(a : ℤ)]) d) (hd : 2 < d) :
    d = a := by
  by_contra hn
  let i : ℕ := if a = 1 then 2 else 1
  have hi : 0 < i ∧ i < d ∧ i ≠ a := by dsimp [i]; split <;> omega
  exact h.different ((generic_trial p a d i (by omega) (by omega)).trans (h.before i hi.1 hi.2.1))

theorem binary_tail {p : Word} {a : ℕ} {ns : List ℕ} (ha : a ≤ 2)
    (h : Follows (p ++ [(a : ℤ)]) ns) : ∀ n ∈ ns, n = 1 ∨ n = 2 := by
  induction ns generalizing p a
  case nil => simp
  case cons d ds ih =>
    cases h with
    | cons hc hs =>
      have hd : d ≤ 2 := by by_contra! hh; have := large_copies hc hh; omega
      have hp := hc.pos
      simpa using And.intro (by omega : d = 1 ∨ d = 2) (ih hd hs)

theorem equal_runs_as_ones (a k : ℕ) (p : Word) (h : Follows p (List.replicate k a)) :
    Follows (p.map (Equiv.swap (a : ℤ) 1)) (List.replicate k 1) := by
  induction k generalizing p
  case zero => exact .nil _
  case succ k ih =>
    cases h with
    | cons hc ht =>
      have hf := (Equiv.swap (a : ℤ) 1).injective
      have hd : resistance (((p ++ [(a : ℤ)]).map (Equiv.swap (a : ℤ) 1))) ≠
          resistance (p.map (Equiv.swap (a : ℤ) 1)) := by
        simpa only [res_map _ hf] using hc.different
      exact .cons ⟨by decide, by omega, by simpa using hd⟩ (by simpa using ih _ ht)

theorem no_four_equal (p : Word) (a : ℕ) : ¬ Follows p [a,a,a,a] := by
  intro h
  exact forbidden_impossible _ (b := [1,1,1,1]) (by decide) (equal_runs_as_ones a 4 p h)

theorem tail_after_four {p : Word} {a b c d : ℕ} {ns : List ℕ}
    (h : Follows p (a :: b :: c :: d :: ns)) :
    ∃ q : Word, Follows q ns ∧ ∀ e ∈ ns, e = 1 ∨ e = 2 := by
  cases h
  rename_i ha h₁
  cases h₁
  rename_i hb h₂
  cases h₂
  rename_i hc h₃
  cases h₃
  rename_i hd ht
  refine ⟨_, ht, binary_tail ?_ ht⟩
  by_contra! hlarge
  obtain rfl := large_copies hd hlarge
  obtain rfl := large_copies hc hlarge
  obtain rfl := large_copies hb hlarge
  exact no_four_equal p _ (.cons ha (.cons hb (.cons hc (.cons hd (.nil _)))))

theorem no_sixteen {p : Word} {w : List ℕ} (hw : w.length = 16) : ¬ Follows p w := by
  intro h
  obtain ⟨a,b,c,d,ns,rfl⟩ : ∃ a b c d ns, w = a :: b :: c :: d :: ns := by
    match w with
    | a :: b :: c :: d :: ns => exact ⟨_,_,_,_,_,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] => simp at hw
  obtain ⟨q,hq,hs⟩ := tail_after_four h
  exact no_twelve (by simpa using hw : ns.length = 12) hs hq

end RunResistance
