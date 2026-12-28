import DijkstraThree.LowerBd.ExecTrans
import DijkstraThree.LowerBd.Phase1Step
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

namespace DijkstraThree

/-- Phase 1: `m` items. The source has `p = m = a`, `i = 0`, `r = b - 2a`. -/
theorem low_phase1 (m p i r : ℕ) :
    Exec (∑ j ∈ Finset.range m, 3 * ((i : ℤ) + 2 * m + r - j - 1))
      ([.L] ++ Rs p ++ Os i ++ Ls (2 * m + r))
      ([.L] ++ Rs (p + m) ++ Os (i + m) ++ Ls r) := by
  induction m generalizing p i with
  | zero => simpa using Exec.refl _
  | succ m ih =>
    have := low_exec_trans (low_phase1_step p i (2 * m + r)) (ih (p + 1) (i + 1))
    convert this using 1
    · rw [Finset.sum_range_succ', add_comm]
      congr 1
      · push_cast; ring
      · apply Finset.sum_congr rfl; intros; push_cast; ring
    · rw [show 2 * (m + 1) + r = 2 * m + r + 2 by omega]
    · rw [show p + 1 + m = p + (m + 1) by omega, show i + 1 + m = i + (m + 1) by omega]

end DijkstraThree
