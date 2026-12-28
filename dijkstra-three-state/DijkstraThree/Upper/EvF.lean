import DijkstraThree.Upper.WordTools

namespace DijkstraThree.Up

/-- Lemma 3, event F. The last R is a letter of `v`, since a letter stands before it. -/
theorem up_ev_F {u w w' : List Sym} (hu : 1 ≤ letters u)
    (hs : sMod w = 2) (hw : w = u ++ [.R]) (hw' : w' = u ++ [.L])
    {ζ2' : ℤ} (hz : IsZeta w' ζ2') :
    (tauW w = 1 ∨ tauW w = 2) ∧ tauW w' = tauW w + 1 ∧ nR w' = nR w - 1 ∧ nO w' = nO w ∧
      cost w w' 1 = (w.length : ℚ) + nO w - 2 * nR w + 3 ∧
      ∃ ζ2, IsZeta w ζ2 ∧ ζ2' ≤ ζ2 := by
  subst hw hw'
  obtain ⟨f1, p1, q1, h1, l1, n1, m1⟩ := ins hu [.R]
  obtain ⟨f2, p2, q2, h2, l2, n2, m2⟩ := ins hu [.L]
  have hs2 : sMod (u ++ [.L]) = 1 := (step_length_sMod (.F u hs)).2
  have hx := fst_LR hu
  have hn := nn u
  cnt
  have ht : tauW (u ++ [.L]) = tauW (u ++ [.R]) + 1 := by
    unfold tauW; rw [f1, f2, hs, hs2]; rcases hx with hx | hx <;> rw [hx] <;> rfl
  have hc : cost (u ++ [.R]) (u ++ [.L]) 1 =
      (((u ++ [.R] : List Sym).length : ℤ) : ℚ) + nO (u ++ [.R]) - 2 * nR (u ++ [.R]) + 3 := by
    unfold cost ref
    rw [f1, f2, hs, hs2, p1, p2, q1, q2, l1, l2, n1, n2, h1]
    rcases hx with hx | hx <;> poly hx hs
  have ht' : tauW (u ++ [.R]) = 1 ∨ tauW (u ++ [.R]) = 2 := by
    unfold tauW; rw [f1, hs]; rcases hx with hx | hx <;> rw [hx] <;> decide
  refine ⟨ht', ht, by omega, by omega, by exact_mod_cast hc, ?_⟩
  rcases hz with h0 | ⟨i, z, hm, h0⟩
  · exact ⟨_, .inl rfl, by omega⟩
  · rw [m2] at hm
    simp only [sub_zero] at hm
    exact ⟨_, .inr ⟨i, z, (m1 _ _).2 (.inl (mark_mk hm rfl (by ring))), rfl⟩, by omega⟩

end DijkstraThree.Up
