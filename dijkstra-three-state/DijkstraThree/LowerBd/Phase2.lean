import DijkstraThree.LowerBd.Phase2Round
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

namespace DijkstraThree

/-- Phase 2: `m` rounds, with `N = p + 3m + c + 1`. The source has `p = 0`, `m = a`,
`c = b' = b - 2a`. -/
theorem low_phase2 (m p c : ℕ) (hc : 2 ≤ m + c) (hs : (c : ℤ) + 1 ≡ 2 * m [ZMOD 3]) :
    Exec (∑ j ∈ Finset.range m, (14 - 2 * ((p : ℤ) + 3 * m + c + 1) + 6 * p + 12 * j))
      ([.L] ++ Os p ++ Rs (2 * m) ++ Os m ++ Ls c)
      ([.L] ++ Os (p + 2 * m) ++ Ls (c + m)) := by
  induction m generalizing p c with
  | zero => simpa using Exec.refl _
  | succ m ih =>
    have hd := hs.dvd
    have := low_exec_trans (low_phase2_round p m c (by omega)
      (by rw [Int.modEq_iff_dvd]; push_cast at hd ⊢; omega))
      (ih (p + 2) (c + 1) (by omega) (by rw [Int.modEq_iff_dvd]; push_cast at hd ⊢; omega))
    have e : (∑ j ∈ Finset.range (m + 1),
        (14 - 2 * ((p : ℤ) + 3 * ((m + 1 : ℕ) : ℤ) + c + 1) + 6 * p + 12 * j))
        = (14 - 2 * ((p : ℤ) + 3 * m + c + 4) + 6 * p) + ∑ j ∈ Finset.range m,
          (14 - 2 * (((p + 2 : ℕ) : ℤ) + 3 * m + ((c + 1 : ℕ) : ℤ) + 1) + 6 * ((p + 2 : ℕ) : ℤ)
            + 12 * j) := by
      rw [Finset.sum_range_succ', add_comm]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
      · push_cast; ring
      · push_cast; ring
    rw [e, show p + 2 * (m + 1) = p + 2 + 2 * m by omega, show c + (m + 1) = c + 1 + m by omega,
      show 2 * (m + 1) = 2 * m + 2 by omega]
    exact this

end DijkstraThree
