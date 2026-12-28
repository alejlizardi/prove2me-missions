import Definitions.Def_DijkstraThree_Worst
import Definitions.Def_DijkstraThree_Exact

namespace DijkstraThree

theorem thm_exact (n : ℕ) (hn : 9 ≤ n) :
    ∃ T : ℕ, IsL n (T : ℚ) ∧ IsWorstCase n T := by sorry

end DijkstraThree
