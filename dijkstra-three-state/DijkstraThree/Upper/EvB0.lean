import DijkstraThree.Upper.WordTools

namespace DijkstraThree.Up

/-- Lemma 3, B with `s = 0`: `τ` goes from 0 to 3. -/
theorem up_ev_B0 {v w w' : List Sym} (hs : sMod w = 0)
    (hw : w = .L :: v) (hw' : w' = .R :: v)
    {ζ2' : ℤ} (hz : IsZeta w' ζ2') :
    tauW w = 0 ∧ tauW w' = 3 ∧ nR w' = nR w ∧ nO w' = nO w ∧
      cost w w' (2 * (v.length : ℤ) + 1) = 2 * (w.length : ℚ) + 3 * nO w - 3 * nR w + 1 ∧
      ∃ ζ2, IsZeta w ζ2 ∧ 0 ≤ ζ2 ∧ ζ2' ≤ ζ2 ∧ ζ2' ≤ 2 * nO w := by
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
  have hs2 : sMod (.R :: v) = 1 := by omega
  have t1 : tauW (.L :: v) = 0 := by unfold tauW; rw [f1, hs]; rfl
  have t2 : tauW (.R :: v) = 3 := by unfold tauW; rw [f2, hs2]; rfl
  have hc : cost (.L :: v) (.R :: v) (2 * (v.length : ℤ) + 1) =
      2 * (((.L :: v : List Sym).length : ℤ) : ℚ) + 3 * nO (.L :: v) - 3 * nR (.L :: v) + 1 := by
    rw [h1]
    unfold cost ref nL nR
    rw [f1, f2, r1, r2, lcons, lcons, hv, hs2]
    poly f1 hs
  refine ⟨t1, t2, rfl, by rw [h1, h2], by exact_mod_cast hc, ?_⟩
  rcases hz with h0 | ⟨i, z, hm, h0⟩
  · exact ⟨_, .inl rfl, by omega, by omega, by omega⟩
  · have hb := mark_bd hm
    rw [r2] at hb
    exact ⟨_, .inr ⟨i, z, hm, rfl⟩, by omega, by omega, by omega⟩

end DijkstraThree.Up
