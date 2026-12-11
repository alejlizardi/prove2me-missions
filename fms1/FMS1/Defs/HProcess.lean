import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# The `H`-bootstrap percolation process

Source: main.tex l.127–134 (Section 1, running text), with the notation `G + e` of l.197.

For a fixed graph `H` (on an arbitrary vertex type `W`) and a starting graph `G` on a finite
vertex type `V`, the `H`-process is the sequence `G₀ := G`,
`E(Gᵢ) := E(Gᵢ₋₁) ∪ {e ∈ (V choose 2) : n_H(Gᵢ₋₁ + e) > n_H(Gᵢ₋₁)}`,
where `n_H` is the number of copies of `H` (Mathlib's `SimpleGraph.copyCount`, which counts
subgraphs isomorphic to `H`).
-/

namespace FMS1

open SimpleGraph

variable {V W : Type*} [Fintype V]

/-- The one-step operator of the `H`-bootstrap percolation process (main.tex l.130–132):
from a graph `G` it adds every pair `e` of vertices such that adding `e` to `G` strictly increases
the number of copies of `H`, `n_H(G + e) > n_H(G)`. Here `G + e` is `G ⊔ fromEdgeSet {e}`
(l.197: same vertex set, edge set `E(G) ∪ {e}`); `n_H` is `SimpleGraph.copyCount`
(unlabelled copies, i.e. subgraphs isomorphic to `H`). A loop `s(v, v)` or an existing edge `e`
never increases the count, so it is never added (and `fromEdgeSet` discards loops anyway). -/
noncomputable def hStep (H : SimpleGraph W) (G : SimpleGraph V) : SimpleGraph V :=
  G ⊔ fromEdgeSet {e : Sym2 V | (G ⊔ fromEdgeSet {e}).copyCount H > G.copyCount H}

/-- The `H`-bootstrap percolation process (`H`-process) on the starting graph `G`
(main.tex l.127–133): the sequence `(Gᵢ)_{i ≥ 0}` with `G₀ := G` and `Gᵢ := hStep H Gᵢ₋₁`
for `i ≥ 1`, i.e. `hProcess H G i` is the graph `Gᵢ` at time `i` (l.235). All `Gᵢ` live on the
vertex type `V` of `G` (`V(Gᵢ) := V(G)`). -/
noncomputable def hProcess (H : SimpleGraph W) (G : SimpleGraph V) (i : ℕ) : SimpleGraph V :=
  (hStep H)^[i] G

/-- The final graph `G̃` of the `H`-process on `G` (main.tex l.133–134): the graph at which the
process stabilises, `G̃ = G_t = G_{t+1} = ⋯`. Since the process only adds edges and `V` is finite,
the sequence is increasing and eventually constant, so its eventual value is its supremum; we
define `G̃` as `⨆ i, Gᵢ` (that this equals `G_t` for all large `t` is a separate lemma). -/
noncomputable def finalGraph (H : SimpleGraph W) (G : SimpleGraph V) : SimpleGraph V :=
  ⨆ i, hProcess H G i

/-- The `H`-process on `G` percolates (main.tex l.134): its final graph is the complete graph
`K_n` on the vertex set of `G`, i.e. `⊤ : SimpleGraph V`. -/
def Percolates (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  finalGraph H G = ⊤

end FMS1
