import DijkstraThree.Upper.WordTools

namespace DijkstraThree.Up

theorem cost_move {w w' : List Sym} (f : fst w' = fst w) (s : sMod w' = sMod w) (p : nL w' = nL w)
    (q : nR w' = nR w) (l : lr (rest w') = lr (rest w)) (n : w'.length = w.length) :
    cost w w' 0 = 0 := by
  unfold cost ref; rw [f, s, p, q, l, n]; push_cast; ring

theorem moves {w w' : List Sym} (f : fst w' = fst w) (s : sMod w' = sMod w) (p : nL w' = nL w)
    (q : nR w' = nR w) (h : nO w' = nO w) (l : lr (rest w') = lr (rest w)) (n : w'.length = w.length)
    (m : ∀ i z, IsMark (rest w') i z → ∃ y, z ≤ y ∧ IsMark (rest w) i y)
    {ζ2' : ℤ} (hz : IsZeta w' ζ2') :
    tauW w' = tauW w ∧ nR w' = nR w ∧ nO w' = nO w ∧ cost w w' 0 = 0 ∧
      ∃ ζ2, IsZeta w ζ2 ∧ ζ2' ≤ ζ2 := by
  have ht : tauW w' = tauW w := by unfold tauW; rw [f, s]
  refine ⟨ht, q, h, cost_move f s p q l n, ?_⟩
  rcases hz with h0 | ⟨i, z, hm, h0⟩
  · exact ⟨_, .inl rfl, by omega⟩
  · obtain ⟨y, hy, hm⟩ := m _ _ hm
    exact ⟨_, .inr ⟨i, y, hm, rfl⟩, by omega⟩

/-- Lemma 3, moves. -/
theorem up_ev_move {W0 : ℤ} {w w' : List Sym} (h : WStepE .move W0 w w')
    {ζ2' : ℤ} (hz : IsZeta w' ζ2') :
    tauW w' = tauW w ∧ nR w' = nR w ∧ nO w' = nO w ∧ cost w w' W0 = 0 ∧
      ∃ ζ2, IsZeta w ζ2 ∧ ζ2' ≤ ζ2 := by
  cases h with
  | moveR u v =>
    have hs : sMod (u ++ .O :: .R :: v) = sMod (u ++ .R :: .O :: v) := (step_length_sMod (.moveR u v)).2
    have hl : (u ++ .O :: .R :: v).length = (u ++ .R :: .O :: v).length := (step_length_sMod (.moveR u v)).1
    rcases Nat.eq_zero_or_pos (letters u) with hu | hu
    · have hu' : letters (u ++ [.O]) = 0 := by rw [letters_append, hu]; rfl
      have hc : ((u ++ [.O] : List Sym).count .O : ℤ) = u.count .O + 1 := by simp
      have e : u ++ Sym.O :: .R :: v = (u ++ [.O]) ++ .R :: v := by simp
      obtain ⟨f1, r1, p1, q1, h1, n1⟩ := fro hu (.inr rfl) (.O :: v)
      obtain ⟨f2, r2, p2, q2, h2, n2⟩ := fro hu' (.inr rfl) (v)
      rw [← e] at f2 r2 p2 q2 h2 n2
      refine moves (by rw [f1, f2]) hs ?_ ?_ ?_ (by rw [r1, r2]; rfl) hl ?_ hz
      · cnt; omega
      · cnt; omega
      · cnt; omega
      · intro i z hm; rw [r2] at hm; rw [r1]; exact ⟨z, le_rfl, by simpa only [isMark_O] using hm⟩
    · obtain ⟨f1, p1, q1, h1, l1, n1, m1⟩ := ins hu (.R :: .O :: v)
      obtain ⟨f2, p2, q2, h2, l2, n2, m2⟩ := ins hu (.O :: .R :: v)
      cnt
      refine moves (by rw [f1, f2]) hs (by omega) (by omega) (by omega) (by rw [l1, l2]) hl ?_ hz
      intro i z hm
      rw [m2] at hm
      rcases hm with hm | hm
      · exact ⟨z, le_rfl, (m1 _ _).2 (.inl hm)⟩
      · rcases hm with ⟨hi, hz⟩ | hm
        · exact ⟨z + 1, by omega, (m1 _ _).2 (.inr (.inl ⟨hi, by omega⟩))⟩
        · exact ⟨z, le_rfl, (m1 _ _).2 (.inr (.inr hm))⟩
  | moveL u v =>
    have hs : sMod (u ++ .L :: .O :: v) = sMod (u ++ .O :: .L :: v) := (step_length_sMod (.moveL u v)).2
    have hl : (u ++ .L :: .O :: v).length = (u ++ .O :: .L :: v).length := (step_length_sMod (.moveL u v)).1
    rcases Nat.eq_zero_or_pos (letters u) with hu | hu
    · have hu' : letters (u ++ [.O]) = 0 := by rw [letters_append, hu]; rfl
      have hc : ((u ++ [.O] : List Sym).count .O : ℤ) = u.count .O + 1 := by simp
      have e : u ++ Sym.O :: .L :: v = (u ++ [.O]) ++ .L :: v := by simp
      obtain ⟨f1, r1, p1, q1, h1, n1⟩ := fro hu' (.inl rfl) (v)
      obtain ⟨f2, r2, p2, q2, h2, n2⟩ := fro hu (.inl rfl) (.O :: v)
      rw [← e] at f1 r1 p1 q1 h1 n1
      refine moves (by rw [f1, f2]) hs ?_ ?_ ?_ (by rw [r1, r2]; rfl) hl ?_ hz
      · cnt; omega
      · cnt; omega
      · cnt; omega
      · intro i z hm; rw [r2] at hm; rw [r1]; exact ⟨z, le_rfl, by simpa only [isMark_O] using hm⟩
    · obtain ⟨f1, p1, q1, h1, l1, n1, m1⟩ := ins hu (.O :: .L :: v)
      obtain ⟨f2, p2, q2, h2, l2, n2, m2⟩ := ins hu (.L :: .O :: v)
      cnt
      refine moves (by rw [f1, f2]) hs (by omega) (by omega) (by omega) (by rw [l1, l2]) hl ?_ hz
      intro i z hm
      rw [m2] at hm
      rcases hm with hm | hm
      · exact ⟨z, le_rfl, (m1 _ _).2 (.inl hm)⟩
      · exact ⟨z, le_rfl, (m1 _ _).2 (.inr hm)⟩

end DijkstraThree.Up
