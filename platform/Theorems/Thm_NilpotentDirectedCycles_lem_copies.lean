import Definitions.Def_NilpotentDirectedCycles_Layered
import Definitions.Def_NilpotentDirectedCycles_Lift
import Definitions.Def_NilpotentDirectedCycles_Reserved
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.ZMod.Basic

namespace NilpotentDirectedCycles

theorem lem_copies {K : Type*} [Group K] [Finite K] {m : ℕ} [NeZero m] (A C : ZMod m → Set K)
    (hA : ∀ i, (A i).Nonempty) (H : Subgroup K) [H.Normal] (d : LiftData A C H) (i : ZMod m)
    (hi : Reserved C H i) (x : K ⧸ H) :
    (∃! n, d.IsCopy i x n) ∧
      ∀ n, d.IsCopy i x n →
        (fun h : H => (h : K)) '' d.liftLabels n =
            {y | ∃ c ∈ C i, y = d.rep n * c * (d.rep (n + 1))⁻¹} ∧
          (fun h : H => (h : K)) '' layerDifferences d.liftLabels n =
            {y | ∃ a ∈ C i, ∃ b ∈ C i, y = d.rep n * (a * b⁻¹) * (d.rep n)⁻¹} := by sorry

end NilpotentDirectedCycles
