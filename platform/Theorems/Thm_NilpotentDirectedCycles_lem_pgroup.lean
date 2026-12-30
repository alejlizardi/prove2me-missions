import Definitions.Def_NilpotentDirectedCycles_HamCycle
import Definitions.Def_NilpotentDirectedCycles_Layered
import Mathlib.GroupTheory.PGroup
import Mathlib.Logic.Relation
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

namespace NilpotentDirectedCycles

theorem lem_pgroup {q : ℕ} [Fact q.Prime] {K : Type*} [Group K] [Finite K] (hK : IsPGroup q K)
    {m : ℕ} [NeZero m] (A : ZMod m → Set K) (hA : ∀ i, (A i).Nonempty)
    (hconn : ∀ x y, Relation.ReflTransGen (layeredDigraph A).Adj x y) :
    HasHamCycle (layeredDigraph A) := by sorry

end NilpotentDirectedCycles
