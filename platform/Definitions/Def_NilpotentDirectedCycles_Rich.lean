import Definitions.Def_NilpotentDirectedCycles_FrattiniQuot
import Definitions.Def_NilpotentDirectedCycles_Layered
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.ZMod.Basic

namespace NilpotentDirectedCycles

universe u

/-- The data that make the layered digraph `L(K; A)` rich, for a finite nilpotent group `K`, a number
`m ≥ 1` and non-empty subsets `A 0, …, A (m - 1)` of `K`.

The source asks that every prime dividing `|X|` divides `|G|`, where `G` is the group of its main
theorem on layered digraphs. The definition depends on `G` only through the set of primes dividing
`|G|`, and this set is the explicit argument `primes`: for a group `G` take
`primes = (Nat.card G).primeFactors`.

`V(K) = K / Φ(K)` is `FrattiniQuot K`, written multiplicatively. Its part `V_p(K)` is the image in
`V(K)` of the Sylow `p`-subgroup of `K` (see `frattiniQuot_decomp`). The group `X` is taken in the
universe of `K`; as `X` is finite, this is no restriction. Nothing is asked of the layers that are not
of the form `layer j x`, except that they are non-empty, as in every `L(K; A)`. -/
structure RichData (primes : Finset ℕ) {K : Type u} [Group K] [Finite K] [Group.IsNilpotent K]
    {m : ℕ} [NeZero m] (A : ZMod m → Set K) where
  /-- every label set is non-empty (the standing assumption on `L(K; A)`) -/
  nonempty : ∀ i, (A i).Nonempty
  /-- the group `X` -/
  X : Type u
  /-- `X` is a group -/
  [groupX : Group X]
  /-- `X` is finite -/
  [finiteX : Finite X]
  /-- `X ≠ 1` -/
  [nontrivialX : Nontrivial X]
  /-- `X` is nilpotent -/
  [nilpotentX : Group.IsNilpotent X]
  /-- every prime dividing `|X|` is in the given set -/
  primeFactors_subset : (Nat.card X).primeFactors ⊆ primes
  /-- the action of `X` on `V(K)` by automorphisms; `x · v` is `act x v` -/
  act : X →* MulAut (FrattiniQuot K)
  /-- for each prime `p` the Sylow `p'`-part of `X`, that is the set of elements whose order is prime
  to `p`, acts trivially on `V_p(K)` -/
  act_trivial : ∀ p : ℕ, p.Prime → ∀ x : X, (orderOf x).Coprime p →
    ∀ P : Sylow p K, ∀ k ∈ P, act x (k : FrattiniQuot K) = (k : FrattiniQuot K)
  /-- the index set `J` -/
  J : Type
  /-- `J` is finite -/
  [finiteJ : Finite J]
  /-- the layer `n(j, x)` -/
  layer : J → X → ZMod m
  /-- the layers `n(j, x)` are distinct -/
  layer_injective : Function.Injective fun q : J × X => layer q.1 q.2
  /-- the number `r_j` -/
  r : J → ℕ
  /-- the labels `a_0^{j,x}, …, a_{r_j}^{j,x}` -/
  label : (j : J) → X → Fin (r j + 1) → K
  /-- the label set of the layer `n(j, x)` is `{a_0^{j,x}, …, a_{r_j}^{j,x}}` -/
  layer_eq : ∀ j x, A (layer j x) = Set.range (label j x)
  /-- the vectors `v_{j,1}, …, v_{j,r_j}` in `V(K)`; `v_{j,i+1}` is `vec j i` for `i = 0, …, r_j - 1` -/
  vec : (j : J) → Fin (r j) → FrattiniQuot K
  /-- `a_i^{j,x} (a_0^{j,x})⁻¹` has image `x · v_{j,i}` in `V(K)`, for `1 ≤ i ≤ r_j` -/
  label_eq : ∀ j x (i : Fin (r j)),
    ((label j x i.succ * (label j x 0)⁻¹ : K) : FrattiniQuot K) = act x (vec j i)
  /-- all the `x · v_{j,i}` together generate `V(K)` -/
  generate : Subgroup.closure {v | ∃ j x, ∃ i : Fin (r j), v = act x (vec j i)} = ⊤

attribute [instance] RichData.groupX RichData.finiteX RichData.nontrivialX RichData.nilpotentX
  RichData.finiteJ

/-- The layered digraph `L(K; A)` of a finite nilpotent group `K` is rich, relative to the set `primes`
of primes: there are a group `X`, an action of `X` on `V(K)`, a finite set `J`, layers, labels and
vectors as in `RichData`. In the source `primes` is the set of primes dividing `|G|`, that is
`(Nat.card G).primeFactors`, for the group `G` of its main theorem on layered digraphs. -/
def IsRich (primes : Finset ℕ) {K : Type u} [Group K] [Finite K] [Group.IsNilpotent K]
    {m : ℕ} [NeZero m] (A : ZMod m → Set K) : Prop :=
  Nonempty (RichData primes A)

end NilpotentDirectedCycles
