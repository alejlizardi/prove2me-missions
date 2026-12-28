import DijkstraThree.Upper.SmallPot
import DijkstraThree.Upper.SmallTab

namespace DijkstraThree

open Up

/-- `T(n) ≤ L(n)` for `9 ≤ n ≤ 70`: the maximum `L(n)` exists, and every run, from any
configuration, has at most `L(n)` steps. -/
theorem thm_upper_small (n : ℕ) (hn : 9 ≤ n) (hn' : n ≤ 70) :
    ∃ l : ℚ, IsL n l ∧ ∀ (k : ℕ) (x : ℕ → Config n), IsRun k x → (k : ℚ) ≤ l := by
  by_cases h : n ∈ [10, 11, 13, 16, 19, 22, 25]
  · exact up_small_tab n h
  · exact up_small_pot n hn hn' h

end DijkstraThree
