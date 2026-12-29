import Definitions.Def_FMS1_HProcess
import Definitions.Def_FMS1_MaxRunningTime
import Definitions.Def_FMS1_RunningTime
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Order.Lattice.Nat

namespace EveryCaterpillar

def Conj1AtTwoT {W : Type*} [Fintype W] (T : SimpleGraph W) : Prop :=
  ∀ n : ℕ, 2 * Fintype.card W ≤ n → FMS1.maxRunningTime T n + 1 ≤ Fintype.card W

end EveryCaterpillar
