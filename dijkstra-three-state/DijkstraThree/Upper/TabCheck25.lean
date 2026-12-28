import DijkstraThree.Upper.Defs

namespace DijkstraThree.Up

/-- The table check at `n = 25`, alone in its file to keep the memory of one build small. -/
theorem tab_check_25 : tabOk 25 (tabOf 25) = true := by
  decide +kernel

end DijkstraThree.Up
