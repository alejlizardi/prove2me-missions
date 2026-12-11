import FMS1.Defs.MaxRunningTime
import FMS1.Cycbp.Basic
import FMS1.Support.MaxBridge
import FMS1.Support.K3Upper
import FMS1.Support.K3Lower
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Proof of `sup.thm_1_2_k3`: Theorem 1.2 for `k = 3` (the triangle)
-/

namespace FMS1

open SimpleGraph

theorem maxRunTime_three_eq (n : ℕ) : Cycbp.maxRunTime 3 n = Nat.clog 2 (n - 1) :=
  Cycbp.maxRunTime_eq_iff.mpr
    ⟨fun G => Cycbp.runTime_three_le n G,
      ⟨pathGraph n, le_antisymm (Cycbp.runTime_three_le n _)
        (Cycbp.clog_le_runTime_three_pathGraph n)⟩⟩

/-- Theorem 1.2, `k = 3`: for large `n`, `M_{K_3}(n) = ⌈log₂(n + 9 − 12 + 2)⌉ = ⌈log₂(n − 1)⌉`. -/
theorem maxRunningTime_cycleGraph_three :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxRunningTime (cycleGraph 3) n : ℤ) =
        ⌈Real.logb (((3 : ℕ) : ℝ) - 1)
          ((n : ℝ) + ((3 : ℕ) : ℝ) ^ 2 - 4 * ((3 : ℕ) : ℝ) + 2)⌉ := by
  refine ⟨2, fun n hn => ?_⟩
  rw [maxRunningTime_cycleGraph_eq_maxRunTime 3 le_rfl n, maxRunTime_three_eq]
  have hb : (((3 : ℕ) : ℝ) - 1) = ((2 : ℕ) : ℝ) := by norm_num
  have hx : ((n : ℝ) + ((3 : ℕ) : ℝ) ^ 2 - 4 * ((3 : ℕ) : ℝ) + 2) = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hb, hx, ← Real.natCeil_logb_natCast]
  rw [Int.natCast_ceil_eq_ceil]
  apply Real.logb_nonneg (by norm_num)
  have : (1 : ℕ) ≤ n - 1 := by omega
  exact_mod_cast this

end FMS1
