import DijkstraThree.LowerBd.Phase3Front
import DijkstraThree.LowerBd.Phase3Back
import DijkstraThree.LowerBd.Phase3Last
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

namespace DijkstraThree

/-- Phase 3 for `k = 3K + 3, 3K, ..., 3`, with `N = h + 3K + 3`. The summand `i` is the value
`k = 3i + 6`; the last term is `k = 3`. -/
theorem low_phase3 (K h : ℕ) :
    Exec ((∑ i ∈ Finset.range K, (10 * ((h : ℤ) + 3 * K + 3) + 5 - 6 * (3 * i + 6)))
        + (10 * ((h : ℤ) + 3 * K + 3) - 15))
      ([.L] ++ Os h ++ Ls (3 * K + 2))
      (Os (h + 3 * K) ++ [.R, .O, .R]) := by
  induction K generalizing h with
  | zero =>
    have := low_exec_trans (low_phase3_front h 0 (by simp)) (low_phase3_last h)
    convert this using 1
    · simp; ring
    · simp
  | succ K ih =>
    have := low_exec_trans (low_exec_trans (low_phase3_front h (3 * K + 3) (by omega))
      (low_phase3_back h (3 * K))) (ih (h + 3))
    convert this using 1
    · rw [Finset.sum_range_succ]
      push_cast
      rw [show (h : ℤ) + 3 + 3 * K + 3 = h + 3 * (K + 1) + 3 by ring]
      ring
    · rw [show 3 * (K + 1) + 2 = 3 * K + 3 + 2 by omega]
    · rw [show h + 3 + 3 * K = h + 3 * (K + 1) by omega]

end DijkstraThree
