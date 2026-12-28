import DijkstraThree.Upper.Defs

namespace DijkstraThree.Up

/-- The finite check for `9 ≤ n ≤ 70` outside the seven exceptional `n`. To be proved by
`decide +kernel` (about 30 seconds for all `n` together). -/
theorem up_start_check :
    ∀ n ∈ List.range 71, 9 ≤ n → n ∉ [10, 11, 13, 16, 19, 22, 25] → startOk n = true := by
  decide +kernel

end DijkstraThree.Up
