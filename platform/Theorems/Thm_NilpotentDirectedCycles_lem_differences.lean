import Definitions.Def_NilpotentDirectedCycles_FrattiniQuot
import Definitions.Def_NilpotentDirectedCycles_Layered
import Mathlib.Logic.Relation
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.ZMod.Basic

namespace NilpotentDirectedCycles

theorem lem_differences {K : Type*} [Group K] [Finite K] [Group.IsNilpotent K] {m : ℕ} [NeZero m]
    (A : ZMod m → Set K) (hA : ∀ i, (A i).Nonempty)
    (h : Subgroup.closure
      {v : FrattiniQuot K | ∃ i, ∃ d ∈ layerDifferences A i, v = (d : FrattiniQuot K)} = ⊤) :
    ∀ x y, Relation.ReflTransGen (layeredDigraph A).Adj x y := by sorry

end NilpotentDirectedCycles
