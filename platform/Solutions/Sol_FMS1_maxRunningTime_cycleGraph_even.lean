import Definitions.Def_FMS1_MaxRunningTime
import Definitions.Def_Cycbp_Extract
import Definitions.Def_Cycbp_Far
import Definitions.Def_Cycbp_LemmaC
import Definitions.Def_FMS1_StepBridge
import Definitions.Def_FMS1_Even_Lower_StepOdd
import Definitions.Def_FMS1_Even_Lower_Present
import Definitions.Def_FMS1_Even_Lower_Ell
import Definitions.Def_FMS1_Even_Upper_NonBip_RepSum
import Definitions.Def_FMS1_Even_Upper_NonBip_MidPath
import Theorems.Thm_FMS1_maxRunningTime_cycleGraph_eq_maxRunTime
import Theorems.Thm_Cycbp_exists_rE_le_runTime
import Theorems.Thm_Cycbp_runTime_le_rE
import Theorems.Thm_Cycbp_rE_eq_ceil_logb
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem runTime_le_maxRunTime (k : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) :
    runTime k G ≤ maxRunTime k n :=
  Finset.le_sup (f := fun G : SimpleGraph (Fin n) => runTime k G) (Finset.mem_univ G)

end Cycbp

open FMS1
open SimpleGraph

/-- Theorem 1.2, even `k ≥ 4`: for large `n`, `M_{C_k}(n) = ⌈log_{k-1}(2n + k² - 5k)⌉`. -/
theorem solution (k : ℕ) (hk : 3 ≤ k) (heven : Even k) :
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
