import DijkstraThree.Defs.Worst
import DijkstraThree.Defs.Conj
import DijkstraThree.Proofs.Run25
import Mathlib.Tactic.NormNum

namespace DijkstraThree

theorem formula2009_25 : formula2009 25 = 1032 := by
  norm_num [formula2009]

theorem not_worst25 : ¬ IsWorstCase 25 1032 := by
  intro h
  obtain ⟨x, hx⟩ := thm_run25
  have := h.1 1034 x hx
  omega

/-- The 2009 conjecture is false. First clause: it is not true that for every `n ≥ 9` the value of
the 2009 formula is the worst-case number of steps. Second clause: it fails at `n = 25`, where the
formula gives 1032 and 1032 is not the worst-case number of steps. -/
theorem thm_conj_false :
    (¬ ∀ n : ℕ, 9 ≤ n → ∃ T : ℕ, (T : ℚ) = formula2009 n ∧ IsWorstCase n T) ∧
      (formula2009 25 = 1032 ∧ ¬ IsWorstCase 25 1032) := by
  refine ⟨fun h => ?_, formula2009_25, not_worst25⟩
  obtain ⟨T, hT, hw⟩ := h 25 (by norm_num)
  rw [formula2009_25] at hT
  have hT' : T = 1032 := by exact_mod_cast hT
  exact not_worst25 (hT' ▸ hw)

end DijkstraThree
