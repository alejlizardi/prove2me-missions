import DijkstraThree.Upper.WordTools

namespace DijkstraThree.Up

/-- Lemma 3, D inside `v`: `ζ' ≤ ζ`, or `ζ' ≤ ζ + 2` for a nonempty mark, where `ζ ≥ -1`;
cost `≥ c_τ(q,h) + 3h + 3`. -/
theorem up_ev_D {u v w w' : List Sym} (hu : 1 ≤ letters u)
    (hw : w = u ++ .R :: .L :: v) (hw' : w' = u ++ .O :: .O :: v)
    {ζ2' : ℤ} (hz : IsZeta w' ζ2') :
    tauW w' = tauW w ∧ nR w' = nR w - 1 ∧ nO w' = nO w + 2 ∧
      Pot.c w.length (tauW w) (nR w) (nO w) + 3 * nO w + 3 ≤ cost w w' 0 ∧
      ∃ ζ2, IsZeta w ζ2 ∧ (ζ2' ≤ ζ2 ∨ (-2 ≤ ζ2 ∧ ζ2' ≤ ζ2 + 4)) := by
  subst hw hw'
  obtain ⟨f1, p1, q1, h1, l1, n1, m1⟩ := ins hu (.R :: .L :: v)
  obtain ⟨f2, p2, q2, h2, l2, n2, m2⟩ := ins hu (.O :: .O :: v)
  have hs : sMod (u ++ .O :: .O :: v) = sMod (u ++ .R :: .L :: v) := (step_length_sMod (.D u v)).2
  have h3 := s3 (u ++ .R :: .L :: v)
  have hx := fst_LR hu
  have hv := len_eq v
  have hn := nn u
  have ht : tauW (u ++ .O :: .O :: v) = tauW (u ++ .R :: .L :: v) := by unfold tauW; rw [f1, f2, hs]
  cnt
  have hc : cost (u ++ .R :: .L :: v) (u ++ .O :: .O :: v) 0 =
      Pot.c (u ++ .R :: .L :: v).length (tauW (u ++ .R :: .L :: v)) (nR (u ++ .R :: .L :: v))
        (nO (u ++ .R :: .L :: v)) + 3 * nO (u ++ .R :: .L :: v) + 3
        + ((2 * nL u + 2 * v.count .R : ℤ) : ℚ) := by
    unfold cost ref tauW
    rw [f1, f2, hs, p1, p2, q1, q2, l1, l2, n1, n2, h1, hv]
    rcases hx with hx | hx <;> rcases h3 with h | h | h <;> poly hx h
  refine ⟨ht, by omega, by omega, ?_, ?_⟩
  · rw [hc]; exact le_add_of_nonneg_right (by exact_mod_cast (by omega))
  have t3 := tau_bd (u ++ .R :: .L :: v)
  rcases hz with h0 | ⟨i, z, hm, h0⟩
  · exact ⟨_, .inl rfl, by omega⟩
  rw [ht] at h0
  rcases (m2 _ _).1 hm with hm | hm
  · have hb := markr_bd hm
    exact ⟨_, .inr ⟨i, z - 2, (m1 _ _).2 (.inl (mark_mk hm rfl (by ring))), rfl⟩, by omega⟩
  · have hb := mark_bd hm
    exact ⟨_, .inr ⟨i + 1, z, (m1 _ _).2 (.inr (.inr (mark_mk hm (by ring) rfl))), rfl⟩, by omega⟩

end DijkstraThree.Up
