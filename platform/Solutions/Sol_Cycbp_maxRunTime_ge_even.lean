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
import Theorems.Thm_Cycbp_maxRunTime_ge_half
import Theorems.Thm_Cycbp_exists_rE_le_runTime_even
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.IntervalCases

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem runTime_le_maxRunTime (k : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) :
    runTime k G ≤ maxRunTime k n :=
  Finset.le_sup (f := fun G : SimpleGraph (Fin n) => runTime k G) (Finset.mem_univ G)

end Cycbp

open Cycbp
open SimpleGraph

/-- **Lower half**, every even `k ≥ 6`: `max(k/2 + 1, r(n,k)) ≤ M_{C_k}(n)` for `n ≥ k`. -/
theorem solution {k n : ℕ} (hk : 6 ≤ k) (heven : Even k) (hkn : k ≤ n) :
    max (k / 2 + 1) (rE n k) ≤ maxRunTime k n := by
  have hke : k % 2 = 0 := Nat.even_iff.mp heven
  have h1 := maxRunTime_ge_half hk hke hkn
  refine max_le h1 ?_
  by_cases hr : 5 ≤ rE n k
  · obtain ⟨G, hG⟩ := exists_rE_le_runTime_even hk heven hkn hr
    exact hG.trans (runTime_le_maxRunTime k G)
  · omega
