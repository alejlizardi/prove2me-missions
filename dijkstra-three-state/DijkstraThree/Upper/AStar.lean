import DijkstraThree.Upper.Defs

namespace DijkstraThree.Up

/-- `a*` is admissible for `9 ≤ n ≤ 70`. -/
theorem up_aStar_adm (n : ℕ) (hn : 9 ≤ n) (hn' : n ≤ 70) : aStar n ∈ admissible n := by
  unfold aStar
  dsimp only
  split_ifs with h
  · exact ⟨by omega, by omega, by unfold Int.ModEq; omega⟩
  · exact ⟨by omega, by omega, by unfold Int.ModEq; omega⟩

end DijkstraThree.Up
