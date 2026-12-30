import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.ZMod.Basic

/-! Layered digraphs over a group, and the differences of a layer. -/

namespace NilpotentDirectedCycles

/-- The layered digraph `L(K; A)` for a group `K`, a number `m ≥ 1` and subsets `A 0, …, A (m - 1)` of
`K`: its vertices are the pairs `(i, k)` with `i` modulo `m` and `k` in `K`, and its arcs are
`(i, k) → (i + 1, k * a)` for `a` in `A i`.

In the source every `A i` is non-empty. The definition does not need this; statements about `L(K; A)`
carry it as the hypothesis `∀ i, (A i).Nonempty`. -/
def layeredDigraph {K : Type*} [Group K] {m : ℕ} [NeZero m] (A : ZMod m → Set K) :
    Digraph (ZMod m × K) where
  Adj x y := y.1 = x.1 + 1 ∧ ∃ a ∈ A x.1, y.2 = x.2 * a

/-- The set of differences of layer `i`: the elements `a * b⁻¹` with `a` and `b` in `A i`. -/
def layerDifferences {K : Type*} [Group K] {m : ℕ} (A : ZMod m → Set K) (i : ZMod m) : Set K :=
  {d | ∃ a ∈ A i, ∃ b ∈ A i, d = a * b⁻¹}

end NilpotentDirectedCycles
