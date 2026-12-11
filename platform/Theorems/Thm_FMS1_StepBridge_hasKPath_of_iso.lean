import Definitions.Def_FMS1_StepBridge
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace FMS1

open SimpleGraph

namespace StepBridge

variable {V : Type*}

theorem hasKPath_of_iso {k : ℕ} (hk : 3 ≤ k) {G G' : SimpleGraph V} {x y : V} (S : G'.Subgraph)
    (e : cycleGraph k ≃g S.coe) (hS : S.Adj x y)
    (hnew : ∀ u v, G'.Adj u v → ¬ G.Adj u v → (u = x ∧ v = y) ∨ (u = y ∧ v = x)) :
    Cycbp.HasKPath G k x y := by sorry

variable [Fintype V] {W : Type*}

end StepBridge

open StepBridge

end FMS1
