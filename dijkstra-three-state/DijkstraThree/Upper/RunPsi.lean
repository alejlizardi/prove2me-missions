import DijkstraThree.Upper.PhiStep
import DijkstraThree.Upper.PhiLeg
import DijkstraThree.Word.Potential
import DijkstraThree.Word.Legit
import DijkstraThree.Word.PosWeight
import DijkstraThree.Word.Step
import DijkstraThree.Word.StepInv

namespace DijkstraThree.Up

/-- Proposition 5 for `n ≥ 9` and every `G` with `GoodPot`: a run has at most `Ψ` of its start many steps. -/
theorem up_run_le_psi {n : ℕ} (hn : 9 ≤ n) {G : ℤ → ℤ → ℤ → ℤ → ℚ}
    (hG : GoodPot ((n : ℤ) - 1) G) {k : ℕ} (hk : 1 ≤ k) {X : ℕ → Config n} (hX : IsRun k X) :
    2 ≤ letters (word (X 0)) ∧ (k : ℚ) ≤ Psi G (word (X 0)) := by
  have hl : ∀ x : Config n, ((word x).length : ℤ) = (n : ℤ) - 1 := by
    intro x; simp [word]; omega
  have hG' : ∀ x : Config n, GoodPot (word x).length G := fun x => by rw [hl]; exact hG
  have hill : ∀ x : Config n, ¬ Legit x → ¬ LegitW (word x) := fun x hx h =>
    hx ((legit_iff_word (by omega) x).2 h)
  have h2 : ∀ x : Config n, ¬ Legit x → 2 ≤ letters (word x) := by
    intro x hx
    by_contra h0; exact hill x hx (.inl (by omega))
  refine ⟨h2 _ (hX 0 (by omega)).1, ?_⟩
  refine run_le_potential (by omega) (fun x => Psi G (word x)) ?_ ?_ hk hX
  · intro x y hx hy hs
    obtain ⟨e, W, h⟩ := word_step (by omega) hs
    have h3 := up_phi_step (hG' x) h (h2 x hx) (h2 y hy)
    have h4 : (1 : ℚ) = wPos (word y) - wPos (word x) + W := by exact_mod_cast pos_weight h
    simp only [Psi]; linarith
  · intro x y hx hy hs
    obtain ⟨e, W, h⟩ := word_step (by omega) hs
    have h3 := up_phi_leg (hG' x) (by have := hl x; omega) h (hill x hx)
      ((legit_iff_word (by omega) y).1 hy)
    have h4 : (1 : ℚ) = wPos (word y) - wPos (word x) + W := by exact_mod_cast pos_weight h
    simp only [Psi]; linarith

end DijkstraThree.Up
