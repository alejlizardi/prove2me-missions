import Definitions.Def_EveryCaterpillar_S12
import Definitions.Def_FMS1_HProcess
import Definitions.Def_FMS1_MaxRunningTime
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Order.Lattice.Nat
import Mathlib.Combinatorics.SimpleGraph.Basic

namespace EveryCaterpillar

open SimpleGraph

theorem lem_s12 (n : ℕ) (hn : 7 ≤ n) :
    FMS1.maxRunningTime S12 n ≤ 3 ∧
    ∀ f : Fin 5 ↪ Fin n,
      (∀ w : Fin n, w ∉ Set.range f →
        (FMS1.hProcess S12 (S12.map f) 1).Adj (f 0) w ∧
        (FMS1.hProcess S12 (S12.map f) 1).Adj (f 1) w) ∧
      FMS1.hProcess S12 (S12.map f) 2 = ⊤ := by sorry

end EveryCaterpillar
