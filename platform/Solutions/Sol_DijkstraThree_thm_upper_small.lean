import Theorems.Thm_DijkstraThree_Up_up_small_pot
import Theorems.Thm_DijkstraThree_Up_up_small_tab

-- from DijkstraThree/Proofs/UpperSmall.lean
namespace DijkstraThree

open Up

end DijkstraThree

open DijkstraThree DijkstraThree.Up in
theorem solution (n : ℕ) (hn : 9 ≤ n) (hn' : n ≤ 70) :
    ∃ l : ℚ, IsL n l ∧ ∀ (k : ℕ) (x : ℕ → Config n), IsRun k x → (k : ℚ) ≤ l := by
  by_cases h : n ∈ [10, 11, 13, 16, 19, 22, 25]
  · exact up_small_tab n h
  · exact up_small_pot n hn hn' h
