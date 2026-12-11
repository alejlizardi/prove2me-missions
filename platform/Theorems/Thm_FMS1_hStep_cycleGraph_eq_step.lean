import Definitions.Def_FMS1_StepBridge
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace FMS1

open SimpleGraph

namespace StepBridge

variable {V : Type*}

variable [Fintype V] {W : Type*}

end StepBridge

open StepBridge

theorem hStep_cycleGraph_eq_step {V : Type*} [Fintype V] (k : ℕ) (hk : 3 ≤ k)
    (G : SimpleGraph V) : hStep (cycleGraph k) G = Cycbp.step k G := by sorry

end FMS1
