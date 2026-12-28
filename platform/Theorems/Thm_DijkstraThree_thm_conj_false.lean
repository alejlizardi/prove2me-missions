import Definitions.Def_DijkstraThree_Worst
import Definitions.Def_DijkstraThree_Conj

namespace DijkstraThree

theorem thm_conj_false :
    (¬ ∀ n : ℕ, 9 ≤ n → ∃ T : ℕ, (T : ℚ) = formula2009 n ∧ IsWorstCase n T) ∧
      (formula2009 25 = 1032 ∧ ¬ IsWorstCase 25 1032) := by sorry

end DijkstraThree
