import DijkstraThree.Upper.Defs

namespace DijkstraThree.Up

/-- The table check at the five smaller `n`. -/
theorem tab_check_small : ∀ n ∈ [10, 11, 13, 16, 19], tabOk n (tabOf n) = true := by
  decide +kernel

end DijkstraThree.Up
