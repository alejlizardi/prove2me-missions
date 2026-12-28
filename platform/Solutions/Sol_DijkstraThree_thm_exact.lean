import Definitions.Def_DijkstraThree_Worst
import Theorems.Thm_DijkstraThree_thm_lower
import Theorems.Thm_DijkstraThree_thm_upper_large
import Theorems.Thm_DijkstraThree_thm_upper_small

-- from DijkstraThree/Proofs/Exact.lean
namespace DijkstraThree

end DijkstraThree

open DijkstraThree in
theorem solution (n : ℕ) (hn : 9 ≤ n) :
    ∃ T : ℕ, IsL n (T : ℚ) ∧ IsWorstCase n T := by
  obtain ⟨l, hl, k, x, hx, hk⟩ := thm_lower n hn
  obtain ⟨l', hl', hu⟩ : ∃ l : ℚ, IsL n l ∧
      ∀ (k : ℕ) (x : ℕ → Config n), IsRun k x → (k : ℚ) ≤ l := by
    rcases le_or_gt n 70 with h | h
    · exact thm_upper_small n hn h
    · exact thm_upper_large n h
  obtain rfl := hl.unique hl'
  obtain rfl := le_antisymm hk (hu k x hx)
  exact ⟨k, hl, fun j y hy => by exact_mod_cast hu j y hy, x, hx⟩
