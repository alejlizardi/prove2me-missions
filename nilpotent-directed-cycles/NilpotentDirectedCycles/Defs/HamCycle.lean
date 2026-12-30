import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-! Directed Hamiltonian cycles of a finite digraph. -/

namespace NilpotentDirectedCycles

/-- The finite digraph `D` has a directed Hamiltonian cycle: with `n` the number of vertices, there is a
cyclic sequence `c 0, c 1, …, c (n - 1)` (indices modulo `n`) that contains every vertex exactly once,
and `D` has the arc `c i → c (i + 1)` for every `i` modulo `n`.

For one vertex this is the loop at the vertex. For two vertices it is the pair of arcs `u → v`, `v → u`.
A digraph without vertices has no Hamiltonian cycle. -/
def HasHamCycle {V : Type*} [Finite V] (D : Digraph V) : Prop :=
  ∃ c : ZMod (Nat.card V) → V, Function.Bijective c ∧ ∀ i, D.Adj (c i) (c (i + 1))

end NilpotentDirectedCycles
