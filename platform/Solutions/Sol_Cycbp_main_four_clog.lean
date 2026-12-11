import Definitions.Def_Cycbp_ChordBase
import Definitions.Def_Cycbp_LemmaC
import Definitions.Def_FMS1_Even_RE
import Definitions.Def_FMS1_Even_Lower_StepOdd
import Definitions.Def_FMS1_Even_Lower_Present
import Definitions.Def_FMS1_Even_Upper_NonBip_RepSum
import Theorems.Thm_Cycbp_main_four
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Cycbp

open SimpleGraph

universe u

theorem rE_four (n : ℕ) : rE n 4 = Nat.clog 3 (2 * n - 4) := by
  unfold rE
  norm_num
  rw [show 2 * n + 16 - 20 = 2 * n - 4 by omega]

end Cycbp

open Cycbp
open SimpleGraph

/-- **`M_{C_4}(n)` for `n ≥ 5`**: `M_{C_4}(n) = ⌈log₃(2n - 4)⌉` (as `Nat.clog`). -/
theorem solution (n : ℕ) (hn : 5 ≤ n) : maxRunTime 4 n = Nat.clog 3 (2 * n - 4) := by
  rw [main_four n hn, rE_four]
