import DijkstraThree.Upper.WordTools

namespace DijkstraThree.Up

/-- Lemma 3, A at the front. -/
theorem up_ev_frontA {u v w w' : List Sym} (hu : letters u = 0)
    (hw : w = u ++ .L :: .L :: v) (hw' : w' = u ++ .R :: .O :: v)
    {ζ2' : ℤ} (hz : IsZeta w' ζ2') :
    tauW w ≤ 2 ∧ tauW w' = tauW w + 1 ∧ nR w' = nR w ∧ nO w' = nO w + 1 ∧
      nO w + 2 ≤ (w.length : ℤ) - nR w ∧
      (w.length : ℚ) + 3 * nO w - nR w + (if tauW w = 0 then 2 else 5)
        ≤ cost w w' (3 * ((v.length : ℤ) + 1)) ∧
      ∃ ζ2, IsZeta w ζ2 ∧ ζ2' ≤ ζ2 := by
  have hs : sMod w' = sMod w := by subst hw hw'; exact (step_length_sMod (.A u v)).2
  have h3 := s3 w
  have hu' : letters (u) = 0 := by exact hu
  have e : w' = (u) ++ .R :: .O :: v := by exact hw'
  obtain ⟨f1, r1, p1, q1, h1, n1⟩ := fro hu (.inl rfl) (.L :: v)
  obtain ⟨f2, r2, p2, q2, h2, n2⟩ := fro hu' (.inr rfl) (.O :: v)
  rw [← e] at f2 r2 p2 q2 h2 n2
  rw [← hw] at f1 r1 p1 q1 h1 n1
  have hO : ((u).count .O : ℤ) = u.count .O + 0 := by simp
  have hv := len_eq v
  cnt
  have ht : tauW w ≤ 2 ∧ tauW w' = tauW w + 1 := by
    unfold tauW; rw [f1, f2, hs]; rcases h3 with h | h | h <;> rw [h] <;> decide
  have b1 : (0 : ℚ) ≤ u.count .O := by positivity
  have b2 : (0 : ℚ) ≤ v.count .O := by positivity
  have b3 : (0 : ℚ) ≤ v.count .R := by positivity
  have b4 : (0 : ℚ) ≤ v.count .L := by positivity
  refine ⟨ht.1, ht.2, by omega, by omega, by omega, ?_, ?_⟩
  · rw [← Int.cast_natCast (R := ℚ) w.length]
    unfold cost ref tauW
    rw [f1, f2, r1, r2, hs, p1, p2, q1, q2, n1, n2, h1, hv, lr_L, lr_O]
    rcases h3 with h | h | h <;> polyi f1 h
  rcases hz with h0 | ⟨i, z, hm, h0⟩
  · exact ⟨_, .inl rfl, by omega⟩
  · rw [r2, isMark_O] at hm
    exact ⟨_, .inr ⟨i, z, by rw [r1, isMark_L]; exact hm, rfl⟩, by omega⟩

end DijkstraThree.Up
