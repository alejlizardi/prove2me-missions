import Definitions.Def_FMS1_HProcess
import Definitions.Def_Cycbp_PathFn
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Support `sup.step_bridge`: the copy-counting `C_k` step equals the path-based step

For `k ≥ 3` and a graph `G` on a finite vertex type, the paper's one-step operator of the
`C_k`-process (adding every pair whose addition increases the number of copies of `C_k`) is the
path-based step `Cycbp.step k`: add `xy` (`x ≠ y`) iff `G` has a simple path on `k` vertices from
`x` to `y`.
-/

namespace FMS1

open SimpleGraph

namespace StepBridge

/-- Adjacency in the `k`-cycle, on natural-number indices. -/
def CAdj (k i j : ℕ) : Prop :=
  i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = k) ∨ (j = 0 ∧ i + 1 = k)

variable {V : Type*}

variable [Fintype V] {W : Type*}

end StepBridge

open StepBridge

end FMS1
