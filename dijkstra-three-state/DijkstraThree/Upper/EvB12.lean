import DijkstraThree.Upper.WordTools

namespace DijkstraThree.Up

/-- Lemma 3, B with `s = 1, 2`. -/
theorem up_ev_B12 {v w w' : List Sym} (hs : sMod w ≠ 0)
    (hw : w = .L :: v) (hw' : w' = .R :: v)
    {ζ2' : ℤ} (hz : IsZeta w' ζ2') :
    tauW w' = tauW w ∧ nR w' = nR w ∧ nO w' = nO w ∧ cost w w' (2 * (v.length : ℤ) + 1) = 0 ∧
      ∃ ζ2, IsZeta w ζ2 ∧ ζ2' = ζ2 := by
  subst hw hw'
  have h3 := s3 (.L :: v)
  have hs2 : sMod (.R :: v) = (sMod (.L :: v) + 1) % 3 := (step_length_sMod (.B v)).2
  have f1 : fst (.L :: v) = .L := rfl
  have f2 : fst (.R :: v) = .R := rfl
  have r1 : rest (.L :: v) = v := rfl
  have r2 : rest (.R :: v) = v := rfl
  have h1 : nO (.L :: v) = v.count .O := cOL v
  have h2 : nO (.R :: v) = v.count .O := cOR v
  have hv := len_eq v
  have hs' : (sMod (.L :: v) = 1 ∧ sMod (.R :: v) = 2) ∨ (sMod (.L :: v) = 2 ∧ sMod (.R :: v) = 0) := by omega
  have ht : tauW (.R :: v) = tauW (.L :: v) := by
    unfold tauW; rw [f1, f2]; rcases hs' with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> rfl
  have hc : cost (.L :: v) (.R :: v) (2 * (v.length : ℤ) + 1) = 0 := by
    unfold cost ref nL nR
    rw [f1, f2, r1, r2, lcons, lcons, hv]
    rcases hs' with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b] <;> poly f1 a
  refine ⟨ht, rfl, by rw [h1, h2], hc, _, ?_, rfl⟩
  rcases hz with h0 | ⟨i, z, hm, h0⟩
  · exact .inl (by rw [h0, ht])
  · exact .inr ⟨i, z, hm, by rw [h0, ht]⟩

end DijkstraThree.Up
