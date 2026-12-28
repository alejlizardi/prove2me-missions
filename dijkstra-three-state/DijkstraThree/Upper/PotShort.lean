import DijkstraThree.Upper.Defs
import DijkstraThree.Pot.QLemmas

namespace DijkstraThree.Up

/-- The explicit `F` at the short words: one option each. -/
theorem up_pot_short (β : ℚ) (N : ℤ) (hβ' : β ≤ 7 / 10) (hN : 8 ≤ N) :
    (∀ τ h : ℤ, 0 ≤ τ → 0 ≤ h → Pot.F β N τ 0 h (-τ) ≤ 0) ∧ Pot.F β N 3 1 (N - 2) (-2) ≤ 0 ∧
      Pot.F β N 0 1 (N - 2) 0 ≤ 6 * (N : ℚ) - 10 ∧ Pot.F β N 2 1 (N - 3) (-1) ≤ 0 ∧
      Pot.F β N 3 2 (N - 4) (-1) ≤ 1 := by
  have hN' : (8 : ℚ) ≤ N := by exact_mod_cast hN
  have key : ∀ τ q h ζ : ℤ, ∀ r : ℚ, 0 ≤ τ → 0 ≤ q → 0 ≤ h → ζ ≤ q - τ → Pot.E τ q h ζ ≤ r →
      Pot.F β N τ q h ζ ≤ r := by
    intro τ q h ζ r h1 h2 h3 h4 h5
    refine (Pot.fLe_iff β N τ q h ζ r h1 h2 h3).1 (Or.inr ⟨0, 0, ζ, ⟨le_rfl, Or.inl rfl, by omega, by omega, by omega⟩, ?_⟩)
    rw [Pot.val_zero, Pot.C_eq]
    simpa using h5
  refine ⟨fun τ h h1 h2 => ?_, ?_, ?_, ?_, ?_⟩
  · exact key _ _ _ _ _ h1 le_rfl h2 (by omega) (Pot.E_zero le_rfl).le
  · exact key _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (Pot.E_unit 3 (N - 2)).le
  · refine key _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
      (Pot.E_le (by linarith) fun _ => ?_)
    rw [Pot.raw_eq]; norm_num [Pot.par]; linarith
  · exact key _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (Pot.E_unit 2 (N - 3)).le
  · refine key _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
      (Pot.E_le (by norm_num) fun _ => ?_)
    rw [Pot.raw_eq]; norm_num [Pot.par]; try linarith

end DijkstraThree.Up
