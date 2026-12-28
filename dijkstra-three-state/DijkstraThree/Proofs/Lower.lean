import DijkstraThree.LowerBd.Run
import DijkstraThree.LowerBd.IsLExists

namespace DijkstraThree

/-- `T(n) ≥ L(n)` for `n ≥ 9`: the maximum `L(n)` exists, and some run has at least `L(n)`
steps. -/
theorem thm_lower (n : ℕ) (hn : 9 ≤ n) :
    ∃ l : ℚ, IsL n l ∧ ∃ (k : ℕ) (x : ℕ → Config n), IsRun k x ∧ l ≤ (k : ℚ) := by
  obtain ⟨l, hl⟩ := low_isL_exists n hn
  obtain ⟨a, ha, rfl⟩ := hl.1
  obtain ⟨k, X, h, hk⟩ := low_run n hn a ha
  exact ⟨_, hl, k, X, h, hk.ge⟩

end DijkstraThree
