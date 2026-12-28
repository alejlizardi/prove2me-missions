import DijkstraThree.Upper.FMinIff
import DijkstraThree.Upper.Lemma6

namespace DijkstraThree.Up

/-- `Ψ ≤ U + h[x = L, q = 0] - G` at some mark (Lemma 6), for every `G`. -/
theorem up_psi_le (G : ℤ → ℤ → ℤ → ℤ → ℚ) (w : List Sym) (hw : 1 ≤ letters w) :
    ∃ ζ2 : ℤ, IsZeta w ζ2 ∧
      Psi G w ≤ U (fst w) (sMod w) w.length (nL w) (nR w) (nO w)
        + (if fst w = .L ∧ nR w = 0 then (nO w : ℚ) else 0) - G (tauW w) (nR w) (nO w) ζ2 := by
  obtain ⟨ζ, h1, h2⟩ := (up_fMin_le_iff G w _).1 le_rfl
  have h3 := up_lemma6 w hw
  refine ⟨ζ, h1, ?_⟩
  unfold Psi Phi ref U
  push_cast at *
  linarith

end DijkstraThree.Up
