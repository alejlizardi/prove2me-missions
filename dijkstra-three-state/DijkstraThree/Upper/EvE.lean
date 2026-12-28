import DijkstraThree.Upper.WordTools

namespace DijkstraThree.Up

/-- Lemma 3, event E: every gap falls by 1, `ζ' = ζ - 1`. -/
theorem up_ev_E {u w w' : List Sym} (hu : 1 ≤ letters u)
    (hs : sMod w = 0) (hw : w = u ++ [.O]) (hw' : w' = u ++ [.L])
    {ζ2' : ℤ} (hz : IsZeta w' ζ2') :
    tauW w' = tauW w + 2 ∧ nR w' = nR w ∧ nO w' = nO w - 1 ∧ cost w w' 1 = 0 ∧
      ∃ ζ2, IsZeta w ζ2 ∧ ζ2' = ζ2 - 2 := by
  subst hw hw'
  obtain ⟨f1, p1, q1, h1, l1, n1, m1⟩ := ins hu [.O]
  obtain ⟨f2, p2, q2, h2, l2, n2, m2⟩ := ins hu [.L]
  have hs2 : sMod (u ++ [.L]) = 1 := (step_length_sMod (.E u hs)).2
  have hx := fst_LR hu
  have hn := nn u
  cnt
  have ht : tauW (u ++ [.L]) = tauW (u ++ [.O]) + 2 := by
    unfold tauW; rw [f1, f2, hs, hs2]; rcases hx with hx | hx <;> rw [hx] <;> rfl
  have hc : cost (u ++ [.O]) (u ++ [.L]) 1 = 0 := by
    unfold cost ref
    rw [f1, f2, hs, hs2, p1, p2, q1, q2, l1, l2, n1, n2]
    rcases hx with hx | hx <;> poly hx hs
  refine ⟨ht, by omega, by omega, hc, ?_⟩
  rcases hz with h0 | ⟨i, z, hm, h0⟩
  · exact ⟨_, .inl rfl, by omega⟩
  · rw [m2] at hm
    simp only [sub_zero] at hm
    exact ⟨_, .inr ⟨i, z + 1, (m1 _ _).2 (mark_mk hm rfl (by ring)), rfl⟩, by omega⟩

end DijkstraThree.Up
