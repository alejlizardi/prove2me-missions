import Definitions.Def_DijkstraThree_Run
import Definitions.Def_DijkstraThree_Exact

namespace DijkstraThree

theorem thm_upper_large (n : ℕ) (hn : 71 ≤ n) :
    ∃ l : ℚ, IsL n l ∧ ∀ (k : ℕ) (x : ℕ → Config n), IsRun k x → (k : ℚ) ≤ l := by sorry

end DijkstraThree
