import DijkstraThree.Upper.WordTools

namespace DijkstraThree.Up

/-- Lemma 3, A inside `v` (a letter stands before the pair): either `ζ' ≤ ζ + 1/2` and the cost is
`≥ 0`, or `ζ = z`, `ζ' = z + 1` with `0 ≤ z ≤ h` and the cost is `≥ 3(h - z)`. -/
theorem up_ev_A {u v w w' : List Sym} (hu : 1 ≤ letters u)
    (hw : w = u ++ .L :: .L :: v) (hw' : w' = u ++ .R :: .O :: v)
    {ζ2' : ℤ} (hz : IsZeta w' ζ2') :
    tauW w' = tauW w ∧ nR w' = nR w + 1 ∧ nO w' = nO w + 1 ∧ ∃ ζ2, IsZeta w ζ2 ∧
      ((ζ2' ≤ ζ2 + 1 ∧ 0 ≤ cost w w' (3 * ((v.length : ℤ) + 1))) ∨
        ∃ z : ℤ, ζ2 = 2 * z ∧ ζ2' = 2 * z + 2 ∧ 0 ≤ z ∧ z ≤ nO w ∧
          3 * ((nO w : ℚ) - z) ≤ cost w w' (3 * ((v.length : ℤ) + 1))) := by
  subst hw hw'
  obtain ⟨f1, p1, q1, h1, l1, n1, m1⟩ := ins hu (.L :: .L :: v)
  obtain ⟨f2, p2, q2, h2, l2, n2, m2⟩ := ins hu (.R :: .O :: v)
  have hs : sMod (u ++ .R :: .O :: v) = sMod (u ++ .L :: .L :: v) := (step_length_sMod (.A u v)).2
  have h3 := s3 (u ++ .L :: .L :: v)
  have hx := fst_LR hu
  have hv := len_eq v
  have hn := nn u
  have ht : tauW (u ++ .R :: .O :: v) = tauW (u ++ .L :: .L :: v) := by unfold tauW; rw [f1, f2, hs]
  cnt
  have hc : cost (u ++ .L :: .L :: v) (u ++ .R :: .O :: v) (3 * ((v.length : ℤ) + 1)) =
      ((nL u + v.count .R + 3 * nO u : ℤ) : ℚ) := by
    unfold cost ref
    rw [f1, f2, hs, p1, p2, q1, q2, l1, l2, n1, n2, hv]
    rcases hx with hx | hx <;> rcases h3 with h | h | h <;> poly hx h
  have hc0 : 0 ≤ cost (u ++ .L :: .L :: v) (u ++ .R :: .O :: v) (3 * ((v.length : ℤ) + 1)) := by
    rw [hc]; exact_mod_cast (by omega)
  have two : ∀ i z : ℤ, IsMark (rest (u ++ .L :: .L :: v)) i z → 0 ≤ z → 2 * z ≤ i - tauW (u ++ .L :: .L :: v) →
      nO u + v.count .O - z ≤ nO u → ζ2' = 2 * z + 2 → ∃ ζ2, IsZeta (u ++ .L :: .L :: v) ζ2 ∧
      ((ζ2' ≤ ζ2 + 1 ∧ 0 ≤ cost (u ++ .L :: .L :: v) (u ++ .R :: .O :: v) (3 * ((v.length : ℤ) + 1))) ∨
        ∃ z : ℤ, ζ2 = 2 * z ∧ ζ2' = 2 * z + 2 ∧ 0 ≤ z ∧ z ≤ nO (u ++ .L :: .L :: v) ∧
          3 * ((nO (u ++ .L :: .L :: v) : ℚ) - z) ≤
            cost (u ++ .L :: .L :: v) (u ++ .R :: .O :: v) (3 * ((v.length : ℤ) + 1))) := by
    intro i z hm z0 h1' h2' h3'
    have := markr_bd hm
    refine ⟨_, .inr ⟨i, z, hm, rfl⟩, .inr ⟨z, by omega, h3', z0, by omega, ?_⟩⟩
    rw [hc, h1]; exact_mod_cast (by omega)
  refine ⟨ht, by omega, by omega, ?_⟩
  rcases hz with h0 | ⟨i, z, hm, h0⟩
  · exact ⟨_, .inl rfl, .inl ⟨by omega, hc0⟩⟩
  rw [ht] at h0
  rcases (m2 _ _).1 hm with hm | ⟨hi, hz⟩ | hm
  · have hb := markr_bd hm
    have hm' := (m1 i (z - 1)).2 (.inl (mark_mk hm rfl (by ring)))
    by_cases hc : 2 * z ≤ i - tauW (u ++ .L :: .L :: v)
    · exact two i (z - 1) hm' (by omega) (by omega) (by omega) (by omega)
    · exact ⟨_, .inr ⟨_, _, hm', rfl⟩, .inl ⟨by omega, hc0⟩⟩
  · by_cases hq : 1 ≤ nR u
    · obtain ⟨y, hy⟩ := mark_last (v := rest u) hq
      have hb := markr_bd hy
      have hm' := (m1 (nR u) (y + v.count .O)).2 (.inl (mark_mk hy rfl (by ring)))
      by_cases hc : 2 * z ≤ i - tauW (u ++ .L :: .L :: v) ∧ y = 0
      · exact two _ _ hm' (by omega) (by omega) (by omega) (by omega)
      · exact ⟨_, .inr ⟨_, _, hm', rfl⟩, .inl ⟨by omega, hc0⟩⟩
    · exact ⟨_, .inl rfl, .inl ⟨by omega, hc0⟩⟩
  · exact ⟨_, .inr ⟨i - 1, z, (m1 _ _).2 (.inr (mark_mk hm (by ring) rfl)), rfl⟩, .inl ⟨by omega, hc0⟩⟩

end DijkstraThree.Up
