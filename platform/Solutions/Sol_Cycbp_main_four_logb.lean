import Definitions.Def_Cycbp_ChordBase
import Definitions.Def_Cycbp_LemmaC
import Definitions.Def_FMS1_Even_RE
import Definitions.Def_FMS1_Even_Lower_StepOdd
import Definitions.Def_FMS1_Even_Lower_Present
import Definitions.Def_FMS1_Even_Upper_NonBip_RepSum
import Theorems.Thm_Cycbp_main_four_clog
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.SpecialFunctions.Log.Base

open Cycbp
open SimpleGraph

/-- **`M_{C_4}(n)` for `n ≥ 5`**, real-logarithm form: `M_{C_4}(n) = ⌈log₃(2n - 4)⌉`. -/
theorem solution (n : ℕ) (hn : 5 ≤ n) :
    maxRunTime 4 n = ⌈Real.logb 3 (2 * (n : ℝ) - 4)⌉₊ := by
  rw [main_four_clog n hn]
  have hR : ((2 * n - 4 : ℕ) : ℝ) = 2 * (n : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hB : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [← hR, ← hB, Real.natCeil_logb_natCast]
