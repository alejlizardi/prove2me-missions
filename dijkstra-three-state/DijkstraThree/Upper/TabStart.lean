import DijkstraThree.Upper.TabGood
import DijkstraThree.Upper.StartId
import DijkstraThree.Upper.PsiLe
import DijkstraThree.Upper.Counts
import DijkstraThree.Upper.ZetaRange

namespace DijkstraThree.Up

/-- Soundness of the table check, the start: `Ψ < F(n,a*) + 1`. -/
theorem up_tab_start (n : ℕ) (T : List (List (List ℕ))) (h : tabOk n T = true) (w : List Sym)
    (hw : w.length + 1 = n) (h2 : 2 ≤ letters w) : Psi (tabG T) w < F n (aStar n) + 1 := by
  obtain ⟨ζ, hζ, hP⟩ := up_psi_le (tabG T) w (by omega)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := up_counts w (by omega)
  have hr := (up_zeta_range w).1 ζ hζ
  have hs := (up_zeta_range w).2 h2
  have hN : (w.length : ℤ) = (n : ℤ) - 1 := by omega
  rw [hN] at hP c1 hs
  have h1 := up_start_id (fst w) (sMod w) ((n : ℤ) - 1) (nL w) (nR w) (nO w) c7 c1 0
  have hx : fst w = .L → tauW w ≤ 2 := by
    intro hx
    unfold tauW; rw [hx]; unfold tau; dsimp only; split_ifs <;> omega
  have hτ : tau (fst w) (sMod w) = tauW w := rfl
  rw [hτ, show 2 * nR w - 2 * nO w - 6 * 0 - tauW w = 2 * nR w - 2 * nO w - tauW w by ring] at h1
  have h6 : Pot.C ((n : ℤ) - 1) (tauW w) (nR w) (nO w) 0 = 0 := by rw [Pot.C_eq]; simp
  have h3 := of_decide_eq_true (tabOk_state h hs).2
  obtain ⟨r1, r2, r3⟩ := hr
  have h4 := dg_mono h hs (ζ := min (2 * nO w) (nR w - tauW w)) (ζ' := ζ)
    ⟨by omega, by omega, by omega⟩ ⟨r1, r2, r3⟩ (by omega)
  change iBase _ _ _ - _ + _ - 1800 * dg T (tauW w) (nR w) (nO w) (min (2 * nO w) (nR w - tauW w)) < _
    at h3
  rw [tabG_eq] at hP
  have h5 : (if fst w = .L ∧ nR w = 0 then (nO w : ℚ) else 0) * 1800 ≤
      ((if nR w = 0 ∧ tauW w ≤ 2 then 1800 * nO w else 0 : ℤ) : ℚ) := by
    have c4' : (0 : ℚ) ≤ nO w := by exact_mod_cast c4
    split_ifs with a b b
    · push_cast; linarith
    · exact absurd ⟨a.2, hx a.1⟩ b
    · push_cast; linarith
    · simp
  have h3' : (((iBase ((n : ℤ) - 1) (tauW w) (2 * nR w - 2 * nO w - tauW w) : ℤ) : ℚ)
      - 1800 * (nO w : ℚ) ^ 2 + ((if nR w = 0 ∧ tauW w ≤ 2 then 1800 * nO w else 0 : ℤ) : ℚ)
      - 1800 * (dg T (tauW w) (nR w) (nO w) (min (2 * nO w) (nR w - tauW w)) : ℚ))
      < 300 * (iF ((n : ℤ) - 1) (aStar n) : ℚ) + 1800 := by exact_mod_cast h3
  rw [iBase_eq _ _ _ c5 c6, iF_eq] at h3'
  have h4' : (dg T (tauW w) (nR w) (nO w) (min (2 * nO w) (nR w - tauW w)) : ℚ) ≤
      dg T (tauW w) (nR w) (nO w) ζ := by exact_mod_cast h4
  linarith

end DijkstraThree.Up
