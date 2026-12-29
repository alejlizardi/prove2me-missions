import Definitions.Def_EveryCaterpillar_Caterpillar
import Definitions.Def_EveryCaterpillar_Conj1
import Definitions.Def_EveryCaterpillar_S12
import Definitions.Def_FMS1_HProcess
import Definitions.Def_FMS1_MaxRunningTime
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Order.Lattice.Nat
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Set.Card
import Mathlib.Order.Bounds.Basic

namespace EveryCaterpillar

open SimpleGraph

theorem thm_main :
    (∀ n : ℕ, 7 ≤ n → FMS1.maxRunningTime S12 n ≤ 3) ∧
    (∀ n : ℕ, 7 ≤ n → ∀ f : Fin 5 ↪ Fin n,
      (∀ w : Fin n, w ∉ Set.range f →
        (FMS1.hProcess S12 (S12.map f) 1).Adj (f 0) w ∧
        (FMS1.hProcess S12 (S12.map f) 1).Adj (f 1) w) ∧
      FMS1.hProcess S12 (S12.map f) 2 = ⊤) ∧
    (∀ n : ℕ, 7 ≤ n → FMS1.maxRunningTime S12 n ≤ 4) ∧
    (∀ (W : Type*) [Fintype W] (T : SimpleGraph W), IsCaterpillar T → Conj1AtTwoT T) := by sorry

end EveryCaterpillar
