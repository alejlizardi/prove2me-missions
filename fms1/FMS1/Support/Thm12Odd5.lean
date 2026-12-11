import FMS1.Defs.MaxRunningTime
import FMS1.Cycbp.MainLog
import FMS1.Support.MaxBridge
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Proof of `sup.thm_1_2_odd5`: Theorem 1.2 restricted to odd `k ≥ 5`
-/

namespace FMS1

open SimpleGraph

/-- `r n k` as a real-logarithm natural ceiling, in the exact form of the statement. -/
theorem r_eq_natCeil_logb_odd5 (k n : ℕ) (hk : 5 ≤ k) :
    Cycbp.r n k =
      ⌈Real.logb ((k : ℝ) - 1) ((n : ℝ) + (k : ℝ) ^ 2 - 4 * (k : ℝ) + 2)⌉₊ := by
  rw [Cycbp.r_eq_ceil_logb]
  have h1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by push_cast [show 1 ≤ k by omega]; ring
  have h2 : ((Cycbp.F k : ℕ) : ℝ) = (k : ℝ) ^ 2 - 4 * k + 2 := by
    have := Cycbp.F_cast (show 4 ≤ k by omega)
    exact_mod_cast this
  rw [h1, Nat.cast_add, h2,
    show (n : ℝ) + ((k : ℝ) ^ 2 - 4 * k + 2) = (n : ℝ) + (k : ℝ) ^ 2 - 4 * k + 2 by ring]

/-- Theorem 1.2, odd `k ≥ 5`: for large `n`,
`M_{C_k}(n) = ⌈log_{k-1}(n + k² - 4k + 2)⌉`. -/
theorem maxRunningTime_cycleGraph_odd5 (k : ℕ) (hodd : Odd k) (hk : 5 ≤ k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxRunningTime (cycleGraph k) n : ℤ) =
        ⌈Real.logb ((k : ℝ) - 1) ((n : ℝ) + (k : ℝ) ^ 2 - 4 * (k : ℝ) + 2)⌉ := by
  refine ⟨(k - 1) ^ k + k, fun n hn => ?_⟩
  have hkn : k ≤ n := by omega
  rw [maxRunningTime_cycleGraph_eq_maxRunTime k (by omega) n, Cycbp.main k n hodd hk hkn]
  have hr : (k + 1) / 2 ≤ Cycbp.r n k := by
    by_contra hlt
    have hle : Cycbp.r n k ≤ k := by omega
    have h := (Cycbp.r_le_iff (n := n) (ρ := k) (show 3 ≤ k by omega)).1 hle
    omega
  rw [max_eq_right hr, r_eq_natCeil_logb_odd5 k n hk]
  have hpos : 0 < ⌈Real.logb ((k : ℝ) - 1) ((n : ℝ) + (k : ℝ) ^ 2 - 4 * (k : ℝ) + 2)⌉₊ := by
    rw [← r_eq_natCeil_logb_odd5 k n hk]; omega
  exact Int.natCast_ceil_eq_ceil (le_of_lt (Nat.ceil_pos.1 hpos))

end FMS1
