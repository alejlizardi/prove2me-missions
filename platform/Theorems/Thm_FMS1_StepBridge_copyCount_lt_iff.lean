import Definitions.Def_FMS1_StepBridge
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace FMS1

open SimpleGraph

namespace StepBridge

variable {V : Type*}

variable [Fintype V] {W : Type*}

theorem copyCount_lt_iff {G G' : SimpleGraph V} (h : G ≤ G') (H : SimpleGraph W) :
    G.copyCount H < G'.copyCount H ↔
      ∃ S : G'.Subgraph, Nonempty (H ≃g S.coe) ∧ ∃ u v, S.Adj u v ∧ ¬ G.Adj u v := by sorry

end StepBridge

open StepBridge

end FMS1
