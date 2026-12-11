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
import Theorems.Thm_Cycbp_maxRunTime_ge_even
import Theorems.Thm_Cycbp_upper_even_all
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

open Cycbp
open SimpleGraph

/-- **The even formula.** For every even `k ≥ 6` and every `n ≥ k`,
`M_{C_k}(n) = max(k/2 + 1, ⌈log_{k−1}(2n + k² − 5k)⌉)` (the logarithm as `Nat.clog`). -/
theorem solution (k n : ℕ) (heven : Even k) (hk : 6 ≤ k) (hkn : k ≤ n) :
    maxRunTime k n = max (k / 2 + 1) (rE n k) :=
  le_antisymm (Finset.sup_le fun G _ => upper_even_all hk heven G)
    (maxRunTime_ge_even hk heven hkn)
