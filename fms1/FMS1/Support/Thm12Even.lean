import FMS1.Defs.MaxRunningTime
import FMS1.Cycbp.Basic
import FMS1.Support.MaxBridge
import FMS1.Support.Even.RE
import FMS1.Support.Even.Lower
import FMS1.Support.Even.Upper
import FMS1.Support.Even.LogForm
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Proof of `sup.thm_1_2_even`: Theorem 1.2 restricted to even `k`
-/

namespace FMS1

open SimpleGraph

/-- Theorem 1.2, even `k ≥ 4`: for large `n`, `M_{C_k}(n) = ⌈log_{k-1}(2n + k² - 5k)⌉`. -/
theorem maxRunningTime_cycleGraph_even (k : ℕ) (hk : 3 ≤ k) (heven : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxRunningTime (cycleGraph k) n : ℤ) =
        ⌈Real.logb ((k : ℝ) - 1) (2 * (n : ℝ) + (k : ℝ) ^ 2 - 5 * (k : ℝ))⌉ := by
  have hk4 : 4 ≤ k := by
    obtain ⟨r, hr⟩ := heven
    omega
  obtain ⟨N₁, hN₁⟩ := Cycbp.exists_rE_le_runTime k hk4 heven
  obtain ⟨N₂, hN₂⟩ := Cycbp.runTime_le_rE k hk4 heven
  refine ⟨max (max N₁ N₂) 3, fun n hn => ?_⟩
  have h1 : N₁ ≤ n := by omega
  have h2 : N₂ ≤ n := by omega
  have h3 : 3 ≤ n := by omega
  have hmax : Cycbp.maxRunTime k n = Cycbp.rE n k := by
    apply le_antisymm
    · exact Finset.sup_le fun G _ => hN₂ n h2 G
    · obtain ⟨G, hG⟩ := hN₁ n h1
      exact hG.trans (Cycbp.runTime_le_maxRunTime k G)
  rw [maxRunningTime_cycleGraph_eq_maxRunTime k hk n, hmax]
  exact Cycbp.rE_eq_ceil_logb k n hk4 h3

end FMS1
