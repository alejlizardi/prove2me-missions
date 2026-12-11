import Definitions.Def_Cycbp_ChordBase
import Definitions.Def_FMS1_Even_RE
import Definitions.Def_FMS1_Even_Upper_NonBip_RepSum
import Theorems.Thm_Cycbp_runTime_four_le_card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.IntervalCases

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
universe u

/-- **Upper bound** (K4.2(c)): every graph on `n` labelled vertices has `τ_4(G) ≤ rE n 4`,
i.e. `⌈log₃(2n - 4)⌉`. -/
theorem solution (n : ℕ) (G : SimpleGraph (Fin n)) : runTime 4 G ≤ rE n 4 := by
  rw [rE_four]
  have h := runTime_four_le_card G
  rwa [Fintype.card_fin] at h
