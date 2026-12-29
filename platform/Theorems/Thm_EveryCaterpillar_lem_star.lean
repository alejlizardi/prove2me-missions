import Definitions.Def_FMS1_MaxRunningTime
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Order.Lattice.Nat

namespace EveryCaterpillar

theorem lem_star (t : ℕ) (ht : 1 ≤ t) (n : ℕ) :
    FMS1.maxRunningTime (completeBipartiteGraph (Fin 1) (Fin (t - 1))) n ≤ t - 1 := by sorry

end EveryCaterpillar
