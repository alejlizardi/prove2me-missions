import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat

/-!
# Proper edge colourings without a rainbow cycle, and `f(n)`

Source: `Rainbow_Cycles/README.md`, section "The object".

A colouring is a function `c : Sym2 V → K` on all unordered pairs of vertices; only its values on the
edges of the graph matter. Every notion below looks at `c` on edges only.
-/

namespace PerryRainbow

open SimpleGraph

variable {V K : Type*}

/-- `c` is a proper edge colouring of `G`: two edges of `G` that share a vertex `u` and have the
same colour are the same edge. -/
def IsProper (G : SimpleGraph V) (c : Sym2 V → K) : Prop :=
  ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj u w → c s(u, v) = c s(u, w) → v = w

/-- The edges of the walk `p` have pairwise different colours (counted with repetition: an edge that
is used twice gives a repeated colour). -/
def IsRainbow {G : SimpleGraph V} (c : Sym2 V → K) {u v : V} (p : G.Walk u v) : Prop :=
  (p.edges.map c).Nodup

/-- No cycle of `G` is rainbow under `c`. Cycles are Mathlib's `SimpleGraph.Walk.IsCycle`
(closed, at least 3 edges, no repeated edge, no repeated vertex except the start). -/
def NoRainbowCycle (G : SimpleGraph V) (c : Sym2 V → K) : Prop :=
  ∀ ⦃v : V⦄ (p : G.Walk v v), p.IsCycle → ¬ IsRainbow c p

/-- `G` has SOME proper edge colouring without a rainbow cycle. The colours are natural numbers,
which for a finite graph allows any number of colours. -/
def RainbowFree (G : SimpleGraph V) : Prop :=
  ∃ c : Sym2 V → ℕ, IsProper G c ∧ NoRainbowCycle G c

/-- `f(n)`: the largest number of edges of an `n`-vertex graph that has some proper edge colouring
without a rainbow cycle (`ex*(n, C)` in the literature, `C` = all cycles). The set is nonempty (the
graph without edges) and bounded (by `n choose 2`), so the supremum in `ℕ` is a maximum. -/
noncomputable def f (n : ℕ) : ℕ :=
  sSup {e : ℕ | ∃ G : SimpleGraph (Fin n), RainbowFree G ∧ G.edgeSet.ncard = e}

end PerryRainbow
