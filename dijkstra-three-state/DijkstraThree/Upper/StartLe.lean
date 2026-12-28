import DijkstraThree.Upper.StartOcc
import DijkstraThree.Upper.StartQ0
import DijkstraThree.Upper.StartCap
import DijkstraThree.Upper.StartOpt
import DijkstraThree.Upper.PsiLe
import DijkstraThree.Upper.Counts
import DijkstraThree.Upper.ZetaRange
import DijkstraThree.Pot.QLemmas

namespace DijkstraThree.Up

/-- For the explicit `F`: `Ψ` at any word with at least two letters is at most `F(n,0)` or one of `g0`, `g1`, `gC` at a pair
`(τ, 2a)` that occurs. For all `n ≥ 9` and all `β`. -/
theorem up_start_le (β : ℚ) (w : List Sym) (hN : 8 ≤ w.length) (hw : 2 ≤ letters w) :
    Psi (Pot.F β w.length) w ≤ Fh w.length 0 ∨ ∃ τ A : ℤ, Occ w.length τ A ∧
      (Psi (Pot.F β w.length) w ≤ g0 w.length τ A ∨ Psi (Pot.F β w.length) w ≤ g1 β w.length τ A ∨
        Psi (Pot.F β w.length) w ≤ gC w.length τ A) := by
  obtain ⟨ζ, hζ, hP⟩ := up_psi_le (Pot.F β w.length) w (by omega)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := up_counts w (by omega)
  obtain ⟨r1, r2, r3⟩ := (up_zeta_range w).1 ζ hζ
  have hF := (Pot.fLe_iff β w.length (tauW w) (nR w) (nO w) ζ _ c5 c3 c4).2 le_rfl
  generalize Psi (Pot.F β w.length) w = P at *
  generalize Pot.F β w.length (tauW w) (nR w) (nO w) ζ = r at hF hP
  unfold tauW at hF
  by_cases hq : nR w = 0
  · left
    rw [hq] at hF hP c1 c7
    have := up_start_q0 β (fst w) (sMod w) w.length (nL w) (nO w) ζ r (by simpa using c7) (by omega)
      (by omega) c2 c4 hF
    simp only [and_true] at hP
    linarith
  · right
    rw [if_neg (fun h => hq h.2), add_zero] at hP
    have occ := up_start_occ _ _ _ _ _ _ c7 c1 c2 c3 c4
    rcases hF with hF | ⟨m, e, Z2, ho, hF⟩
    · have h1 := up_start_cap _ _ _ _ _ _ c7 c1
      have h2 := occ 0 le_rfl (by omega)
      rw [show 2 * nR w - 2 * nO w - 6 * 0 - tau (fst w) (sMod w)
        = 2 * nR w - 2 * nO w - tau (fst w) (sMod w) by ring] at h2
      exact ⟨_, _, h2, Or.inr (Or.inr (by linarith))⟩
    · have h2 := occ m ho.1 (by have := ho.2.2.1; have := ho.2.1; omega)
      rcases ho.2.1 with rfl | rfl
      · have h1 := up_start_opt0 β _ _ _ _ _ _ c7 c1 c4 ζ m Z2 r2 ho
        exact ⟨_, _, h2, Or.inl (by linarith)⟩
      · have h1 := up_start_opt1 β _ _ _ _ _ _ c7 c1 c4 ζ m Z2 r2 ho
        exact ⟨_, _, h2, Or.inr (Or.inl (by linarith))⟩

end DijkstraThree.Up
