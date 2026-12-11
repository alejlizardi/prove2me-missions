import Definitions.Def_Cycbp_ChordBase
import Definitions.Def_Cycbp_LemmaC
import Definitions.Def_FMS1_Even_RE
import Definitions.Def_FMS1_Even_Lower_StepOdd
import Definitions.Def_FMS1_Even_Lower_Present
import Definitions.Def_FMS1_Even_Upper_NonBip_RepSum
import Theorems.Thm_Cycbp_upper_four
import Theorems.Thm_Cycbp_lower_four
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

variable {V : Type u}

theorem runTime_le_maxRunTime (k : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) :
    runTime k G ≤ maxRunTime k n :=
  Finset.le_sup (f := fun G : SimpleGraph (Fin n) => runTime k G) (Finset.mem_univ G)

end Cycbp

open Cycbp
open SimpleGraph

/-- **`M_{C_4}(n)` for `n ≥ 5`**, in the form of the even formula: `M_{C_4}(n) = rE n 4`. -/
theorem solution (n : ℕ) (hn : 5 ≤ n) : maxRunTime 4 n = rE n 4 := by
  refine le_antisymm (Finset.sup_le fun G _ => upper_four n G) ?_
  obtain ⟨G, hG⟩ := lower_four n hn
  exact hG.trans (runTime_le_maxRunTime 4 G)
