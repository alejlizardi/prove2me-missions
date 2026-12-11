import Definitions.Def_FMS1_StepBridge
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace FMS1

open SimpleGraph

namespace StepBridge

variable {V : Type*}

theorem copy_of_hasKPath {k : ℕ} (hk : 3 ≤ k) {G : SimpleGraph V} {x y : V}
    (hp : Cycbp.HasKPath G k x y) :
    ∃ S : (G ⊔ fromEdgeSet {s(x, y)}).Subgraph, Nonempty (cycleGraph k ≃g S.coe) ∧ S.Adj x y := by sorry

variable [Fintype V] {W : Type*}

end StepBridge

open StepBridge

end FMS1
