import DijkstraThree.Defs.Worst
import DijkstraThree.Proofs.Lower
import DijkstraThree.Proofs.UpperLarge
import DijkstraThree.Proofs.UpperSmall

namespace DijkstraThree

/-- `T(n) = L(n)` for every `n ≥ 9`: the maximum `L(n)` exists, it is a natural number `T`, and
`T` is the worst-case number of steps (no run is longer, and some run has exactly `T` steps). -/
theorem thm_exact (n : ℕ) (hn : 9 ≤ n) :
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

end DijkstraThree
