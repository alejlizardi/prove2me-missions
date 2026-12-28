import DijkstraThree.Upper.WordTools

namespace DijkstraThree.Up

/-- Lemma 3, C at the front (no letter before the pair, one after it): `ζ' = ζ`, for a nonempty
mark with gap `z`. -/
theorem up_ev_frontC {u v w w' : List Sym} (hu : letters u = 0) (hv : 1 ≤ letters v)
    (hw : w = u ++ .R :: .R :: v) (hw' : w' = u ++ .O :: .L :: v)
    {ζ2' : ℤ} (hz : IsZeta w' ζ2') :
    1 ≤ tauW w ∧ tauW w' = tauW w - 1 ∧ nR w' = nR w - 1 ∧ nO w' = nO w + 1 ∧
      IsZeta w ζ2' ∧ 1 - tauW w ≤ ζ2' ∧ ∃ z : ℤ, 0 ≤ z ∧ ζ2' ≤ 2 * z ∧
        3 * (z : ℚ) + (if tauW w = 3 then 3 else 0) ≤ cost w w' (-3 * (v.length : ℤ)) := by
  have hs : sMod w' = sMod w := by subst hw hw'; exact (step_length_sMod (.C u v)).2
  have h3 := s3 w
  have hu' : letters (u ++ [.O]) = 0 := by rw [letters_append, hu]; rfl
  have e : w' = (u ++ [.O]) ++ .L :: v := by rw [hw']; simp
  obtain ⟨f1, r1, p1, q1, h1, n1⟩ := fro hu (.inr rfl) (.R :: v)
  obtain ⟨f2, r2, p2, q2, h2, n2⟩ := fro hu' (.inl rfl) (v)
  rw [← e] at f2 r2 p2 q2 h2 n2
  rw [← hw] at f1 r1 p1 q1 h1 n1
  have hO : ((u ++ [.O] : List Sym).count .O : ℤ) = u.count .O + 1 := by simp
  have hv := len_eq v
  cnt
  have ht : 1 ≤ tauW w ∧ tauW w' = tauW w - 1 := by
    unfold tauW; rw [f1, f2, hs]; rcases h3 with h | h | h <;> rw [h] <;> decide
  have b1 : (0 : ℚ) ≤ u.count .O := by positivity
  have b2 : (0 : ℚ) ≤ v.count .O := by positivity
  have b3 : (0 : ℚ) ≤ v.count .R := by positivity
  have b4 : (0 : ℚ) ≤ v.count .L := by positivity
  refine ⟨ht.1, ht.2, by omega, by omega, ?_, ?_, v.count .O, by omega, ?_, ?_⟩
  · rcases hz with h0 | ⟨i, z, hm, h0⟩
    · refine .inr ⟨1, v.count .O, ?_, by omega⟩
      rw [r1, isMark_R]; exact .inl ⟨rfl, rfl⟩
    · rw [r2] at hm
      refine .inr ⟨i + 1, z, ?_, by omega⟩
      rw [r1, isMark_R]; exact .inr (mark_mk hm (by ring) rfl)
  · rcases hz with h0 | ⟨i, z, hm, h0⟩
    · omega
    · have := markr_bd hm
      have := tau_bd w; omega
  · rcases hz with h0 | ⟨i, z, hm, h0⟩
    · omega
    · rw [r2] at hm
      have := mark_bd hm; omega
  · unfold cost ref tauW
    rw [f1, f2, r1, r2, hs, p1, p2, q1, q2, n1, n2, hO, hv, lr_R]
    rcases h3 with h | h | h <;> polyi f1 h

end DijkstraThree.Up
