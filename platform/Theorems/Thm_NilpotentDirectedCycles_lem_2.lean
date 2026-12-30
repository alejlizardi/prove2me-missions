import Definitions.Def_NilpotentDirectedCycles_FrattiniQuot
import Definitions.Def_NilpotentDirectedCycles_Layered
import Definitions.Def_NilpotentDirectedCycles_Lift
import Definitions.Def_NilpotentDirectedCycles_Reserved
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.ZMod.Basic

namespace NilpotentDirectedCycles

theorem lem_2 {K : Type*} [Group K] [Finite K] [Group.IsNilpotent K] {m : ℕ} [NeZero m]
    (A C : ZMod m → Set K) (hA : ∀ i, (A i).Nonempty) (H : Subgroup K) [H.Normal]
    (d : LiftData A C H) (S : Set (ZMod m)) (hS : ∀ i ∈ S, Reserved C H i)
    (hH : H = Subgroup.normalClosure {g : K | ∃ i ∈ S, g ∈ layerDifferences C i}) :
    Subgroup.closure
        {v : FrattiniQuot H | ∃ i ∈ S, ∃ x n, d.IsCopy i x n ∧
          ∃ g ∈ layerDifferences d.liftLabels n, v = (g : FrattiniQuot H)} = ⊤ ∧
      ∀ x y, Relation.ReflTransGen (layeredDigraph d.liftLabels).Adj x y := by sorry

end NilpotentDirectedCycles
