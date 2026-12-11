import Definitions.Def_FMS1_RunningTime

/-!
# The maximum running time `M_H(n)`

Source: Definition 1.1, main.tex l.143–146 (def:maxruntime):
"For `n ∈ ℕ`, we define `M_H(n)` to be the maximum running time of the `H`-bootstrap process over
all choices of starting graph `G` with `n` vertices, that is, `M_H(n) := max_{|V(G)| = n} τ_H(G)`."

The family of "all graphs with `n` vertices" is represented by all simple graphs on the fixed
`n`-element vertex type `Fin n` (the paper itself regards such graphs as subgraphs of `K_n`,
l.238). That this gives the same number as ranging over all `n`-vertex graphs on any vertex type
rests on the invariance of `τ_H` under relabelling of vertices, which is a separate lemma.
-/

namespace FMS1

open SimpleGraph

variable {W : Type*}

/-- `M_H(n)`, the maximum running time of the `H`-bootstrap process over all starting graphs with
`n` vertices (Definition 1.1, main.tex l.143–146): the largest value of `τ_H(G)`
(`FMS1.runningTime H G`) as `G` ranges over all simple graphs on the vertex set `Fin n`.
This is a genuine maximum: there are finitely many such graphs and at least one (the empty graph),
so the maximum `Finset.sup'` is taken over a finite nonempty set and is attained.
For `n = 0` the only graph is the empty graph on no vertices, whose process never changes, so
`M_H(0) = 0`. -/
noncomputable def maxRunningTime (H : SimpleGraph W) (n : ℕ) : ℕ :=
  (Finset.univ : Finset (SimpleGraph (Fin n))).sup' Finset.univ_nonempty
    (fun G => runningTime H G)

end FMS1
