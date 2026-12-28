import Definitions.Def_DijkstraThree_Worst
import Definitions.Def_DijkstraThree_Conj
import Theorems.Thm_DijkstraThree_thm_run25
import Mathlib.Tactic.NormNum

-- from DijkstraThree/Proofs/ConjFalse.lean
namespace DijkstraThree

theorem formula2009_25 : formula2009 25 = 1032 := by
  norm_num [formula2009]

theorem not_worst25 : ¬ IsWorstCase 25 1032 := by
  intro h
  obtain ⟨x, hx⟩ := thm_run25
  have := h.1 1034 x hx
  omega

end DijkstraThree

open DijkstraThree in
theorem solution :
    (¬ ∀ n : ℕ, 9 ≤ n → ∃ T : ℕ, (T : ℚ) = formula2009 n ∧ IsWorstCase n T) ∧
      (formula2009 25 = 1032 ∧ ¬ IsWorstCase 25 1032) := by
  refine ⟨fun h => ?_, formula2009_25, not_worst25⟩
  obtain ⟨T, hT, hw⟩ := h 25 (by norm_num)
  rw [formula2009_25] at hT
  have hT' : T = 1032 := by exact_mod_cast hT
  exact not_worst25 (hT' ▸ hw)
