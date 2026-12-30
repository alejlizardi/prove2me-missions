import Definitions.Def_NilpotentDirectedCycles_Layered
import Definitions.Def_NilpotentDirectedCycles_Lift
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.ZMod.Basic

namespace NilpotentDirectedCycles

/-- Layer `i` is *reserved*: `C i` is constant mod `H`, that is, any two elements of `C i` have the same
class in `K ⧸ H`. -/
def Reserved {K : Type*} [Group K] {m : ℕ} (C : ZMod m → Set K) (H : Subgroup K) (i : ZMod m) :
    Prop :=
  ∀ a ∈ C i, ∀ b ∈ C i, (a : K ⧸ H) = (b : K ⧸ H)

/-- The index `n` (modulo `M = m * |K / H|`) is the copy `(i, x)`, for a layer `i` and an element `x` of
`K ⧸ H`: layer `i` is reserved, and the `n`-th vertex `(i_n, H k_n)` of the Hamiltonian cycle has
`i_n = i` and `H k_n = x`.

That there is exactly one such `n` for each reserved `i` and each `x` is a statement of its own and is
not part of this definition. -/
def LiftData.IsCopy {K : Type*} [Group K] {m : ℕ} [NeZero m] {A C : ZMod m → Set K}
    {H : Subgroup K} [H.Normal] (d : LiftData A C H) (i : ZMod m) (x : K ⧸ H)
    (n : ZMod (m * Nat.card (K ⧸ H))) : Prop :=
  Reserved C H i ∧ d.idx n = i ∧ (d.rep n : K ⧸ H) = x

end NilpotentDirectedCycles
