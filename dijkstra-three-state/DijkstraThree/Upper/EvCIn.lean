import DijkstraThree.Upper.WordTools

namespace DijkstraThree.Up

/-- Lemma 3, C inside `v`: `ζ' ≤ ζ + 1`, cost `≥ c_τ(q,h)`. -/
theorem up_ev_C {u v w w' : List Sym} (hu : 1 ≤ letters u)
    (hw : w = u ++ .R :: .R :: v) (hw' : w' = u ++ .O :: .L :: v)
    {ζ2' : ℤ} (hz : IsZeta w' ζ2') :
    tauW w' = tauW w ∧ nR w' = nR w - 2 ∧ nO w' = nO w + 1 ∧
      Pot.c w.length (tauW w) (nR w) (nO w) ≤ cost w w' (-3 * (v.length : ℤ)) ∧
      ∃ ζ2, IsZeta w ζ2 ∧ ζ2' ≤ ζ2 + 2 := by
  subst hw hw'
  obtain ⟨f1, p1, q1, h1, l1, n1, m1⟩ := ins hu (.R :: .R :: v)
  obtain ⟨f2, p2, q2, h2, l2, n2, m2⟩ := ins hu (.O :: .L :: v)
  have hs : sMod (u ++ .O :: .L :: v) = sMod (u ++ .R :: .R :: v) := (step_length_sMod (.C u v)).2
  have h3 := s3 (u ++ .R :: .R :: v)
  have hx := fst_LR hu
  have hv := len_eq v
  have hn := nn u
  have ht : tauW (u ++ .O :: .L :: v) = tauW (u ++ .R :: .R :: v) := by unfold tauW; rw [f1, f2, hs]
  cnt
  have hc : cost (u ++ .R :: .R :: v) (u ++ .O :: .L :: v) (-3 * (v.length : ℤ)) =
      Pot.c (u ++ .R :: .R :: v).length (tauW (u ++ .R :: .R :: v)) (nR (u ++ .R :: .R :: v))
        (nO (u ++ .R :: .R :: v)) + ((nL u + v.count .R + 3 * v.count .O : ℤ) : ℚ) := by
    unfold cost ref tauW
    rw [f1, f2, hs, p1, p2, q1, q2, l1, l2, n1, n2, h1, hv]
    rcases hx with hx | hx <;> rcases h3 with h | h | h <;> poly hx h
  refine ⟨ht, by omega, by omega, ?_, ?_⟩
  · rw [hc]; exact le_add_of_nonneg_right (by exact_mod_cast (by omega))
  rcases hz with h0 | ⟨i, z, hm, h0⟩
  · exact ⟨_, .inl rfl, by omega⟩
  rw [ht] at h0
  rcases (m2 _ _).1 hm with hm | hm
  · exact ⟨_, .inr ⟨i, z - 1, (m1 _ _).2 (.inl (mark_mk hm rfl (by ring))), rfl⟩, by omega⟩
  · exact ⟨_, .inr ⟨i + 2, z, (m1 _ _).2 (.inr (.inr (.inr (mark_mk hm (by ring) rfl)))), rfl⟩, by omega⟩

end DijkstraThree.Up
