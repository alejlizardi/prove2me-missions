import Definitions.Def_DijkstraThree_Run
import Definitions.Def_DijkstraThree_Exact

namespace DijkstraThree

theorem thm_lower (n : ℕ) (hn : 9 ≤ n) :
    ∃ l : ℚ, IsL n l ∧ ∃ (k : ℕ) (x : ℕ → Config n), IsRun k x ∧ l ≤ (k : ℚ) := by sorry

end DijkstraThree
