import Definitions.Def_DijkstraThree_Run
import Definitions.Def_DijkstraThree_Exact

namespace DijkstraThree.Up

theorem up_small_tab (n : ℕ) (hn : n ∈ [10, 11, 13, 16, 19, 22, 25]) :
    ∃ l : ℚ, IsL n l ∧ ∀ (k : ℕ) (x : ℕ → Config n), IsRun k x → (k : ℚ) ≤ l := by sorry

end DijkstraThree.Up
