import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Set.Defs

/-! The Cayley digraph of a group. -/

namespace NilpotentDirectedCycles

/-- The Cayley digraph `Cay(G; T)`: its vertices are the elements of the group `G`, and its arcs are
`g → g * t` for `g` in `G` and `t` in `T`. If `1` is in `T`, every vertex has a loop. -/
def cayleyDigraph {G : Type*} [Group G] (T : Set G) : Digraph G where
  Adj g h := ∃ t ∈ T, h = g * t

end NilpotentDirectedCycles
