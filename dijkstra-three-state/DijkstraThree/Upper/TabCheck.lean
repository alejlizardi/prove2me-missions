import DijkstraThree.Upper.TabCheck25
import DijkstraThree.Upper.TabCheck22
import DijkstraThree.Upper.TabCheckSmall

namespace DijkstraThree.Up

/-- The check of the seven tables. To be proved by `decide +kernel`. -/
theorem up_tab_check : ∀ n ∈ [10, 11, 13, 16, 19, 22, 25], tabOk n (tabOf n) = true := by
  intro n hn
  by_cases h : n ∈ [10, 11, 13, 16, 19]
  · exact tab_check_small n h
  · have h2 : n = 22 ∨ n = 25 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn h
      omega
    rcases h2 with h2 | h2
    · rw [h2]; exact tab_check_22
    · rw [h2]; exact tab_check_25

end DijkstraThree.Up
