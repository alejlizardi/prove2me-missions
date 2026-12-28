import Definitions.Def_DijkstraThree_Run
import Definitions.Def_DijkstraThree_Exact

namespace DijkstraThree

theorem thm_upper_small (n : ℕ) (hn : 9 ≤ n) (hn' : n ≤ 70) :
    ∃ l : ℚ, IsL n l ∧ ∀ (k : ℕ) (x : ℕ → Config n), IsRun k x → (k : ℚ) ≤ l := by sorry

end DijkstraThree
