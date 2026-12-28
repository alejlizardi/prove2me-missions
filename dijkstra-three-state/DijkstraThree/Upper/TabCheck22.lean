import DijkstraThree.Upper.Defs

namespace DijkstraThree.Up

/-- The table check at `n = 22`, alone in its file to keep the memory of one build small. -/
theorem tab_check_22 : tabOk 22 (tabOf 22) = true := by
  decide +kernel

end DijkstraThree.Up
