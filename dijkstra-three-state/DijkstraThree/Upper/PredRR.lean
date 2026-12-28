import DijkstraThree.Upper.Short

namespace DijkstraThree.Up

theorem snoc_cases (v : List Sym) : v = [] ∨ ∃ v' x, v = v' ++ [x] := by
  induction v using List.reverseRecOn with
  | nil => exact .inl rfl
  | append_singleton v x _ => exact .inr ⟨v, x, rfl⟩

theorem end_RR {u0 v u : List Sym} {a b : Sym} (h : u0 ++ a :: b :: v = u ++ [.R, .R]) :
    (a = .R ∧ b = .R) ∨ (v = [.R] ∧ b = .R) ∨ ∃ v', v = v' ++ [.R, .R] ∧ u = u0 ++ a :: b :: v' := by
  rcases snoc_cases v with rfl | ⟨v1, x, rfl⟩
  · have := (List.append_inj' h rfl).2
    simp only [List.cons.injEq, and_true] at this
    exact .inl this
  · have h' : (u0 ++ a :: b :: v1) ++ [x] = (u ++ [.R]) ++ [.R] := by simpa using h
    obtain ⟨h1, h2⟩ := List.append_inj' h' rfl
    simp only [List.cons.injEq, and_true] at h2
    subst h2
    rcases snoc_cases v1 with rfl | ⟨v2, y, rfl⟩
    · have h1' : (u0 ++ [a]) ++ [b] = u ++ [.R] := by simpa using h1
      have := (List.append_inj' h1' rfl).2
      simp only [List.cons.injEq, and_true] at this
      exact .inr (.inl ⟨rfl, this⟩)
    · have h1' : (u0 ++ a :: b :: v2) ++ [y] = u ++ [.R] := by simpa using h1
      obtain ⟨h3, h4⟩ := List.append_inj' h1' rfl
      simp only [List.cons.injEq, and_true] at h4
      subst h4
      exact .inr (.inr ⟨v2, by simp, h3.symm⟩)

theorem lets_append (u v : List Sym) : lets (u ++ v) = lets u ++ lets v := by simp [lets]

theorem zero_facts {u : List Sym} (h : letters u = 0) : wPos u = 0 ∧ bal u = 0 ∧ lets u = [] := by
  obtain ⟨k, rfl⟩ := letters_eq_zero u h
  refine ⟨?_, bal_holes k, by simp [lets, holes]⟩
  clear h
  induction k with
  | zero => rfl
  | succ k ih => rw [holes, List.replicate_succ, wPos, ih]; simp [Sym.sgn]

/-- The word with exactly two letters, `RR` at the last two positions, arises from an illegitimate word
only by D in `RLRR`. -/
theorem up_pred_RR {e : Event} {W0 : ℤ} {w w' u : List Sym} (h : WStepE e W0 w w')
    (hw' : w' = u ++ [.R, .R]) (hu : letters u = 0) (hl : ¬ LegitW w) :
    W0 = 0 ∧ lets w = [.R, .L, .R, .R] := by
  cases h with
  | moveR u0 v =>
    rcases end_RR hw' with ⟨h, -⟩ | ⟨rfl, -⟩ | ⟨v', rfl, rfl⟩
    · cases h
    · refine absurd (.inr ⟨?_, u0 ++ [.R, .O], .inr (by simp)⟩) hl
      have := congrArg letters hw'
      rw [letters_append, letters_append, hu] at this
      rw [letters_append]; exact this
    · rw [letters_append, letters_O, letters_R] at hu; omega
  | moveL u0 v =>
    rcases end_RR hw' with ⟨h, -⟩ | ⟨-, h⟩ | ⟨v', rfl, rfl⟩
    · cases h
    · cases h
    · rw [letters_append, letters_L] at hu; omega
  | A u0 v =>
    rcases end_RR hw' with ⟨-, h⟩ | ⟨-, h⟩ | ⟨v', rfl, rfl⟩
    · cases h
    · cases h
    · rw [letters_append, letters_R] at hu; omega
  | C u0 v =>
    rcases end_RR hw' with ⟨h, -⟩ | ⟨-, h⟩ | ⟨v', rfl, rfl⟩
    · cases h
    · cases h
    · rw [letters_append, letters_O, letters_L] at hu; omega
  | D u0 v =>
    rcases end_RR hw' with ⟨h, -⟩ | ⟨-, h⟩ | ⟨v', rfl, rfl⟩
    · cases h
    · cases h
    · rw [letters_append, letters_O, letters_O] at hu
      refine ⟨rfl, ?_⟩
      rw [lets_append, (zero_facts (by omega : letters u0 = 0)).2.2, lets_cons_R, lets_cons_L,
        lets_append, (zero_facts (by omega : letters v' = 0)).2.2]
      rfl
  | B v =>
    rcases u with _ | ⟨c, u⟩
    · simp only [List.nil_append, List.cons.injEq, true_and] at hw'
      subst hw'
      exact absurd (.inr ⟨rfl, [.L], .inr rfl⟩) hl
    · simp only [List.cons_append, List.cons.injEq] at hw'
      obtain ⟨rfl, -⟩ := hw'
      rw [letters_R] at hu; omega
  | E u0 hs =>
    have h' : u0 ++ [.L] = (u ++ [.R]) ++ [.R] := by simpa using hw'
    have := (List.append_inj' h' rfl).2
    simp at this
  | F u0 hs =>
    have h' : u0 ++ [.L] = (u ++ [.R]) ++ [.R] := by simpa using hw'
    have := (List.append_inj' h' rfl).2
    simp at this

end DijkstraThree.Up
