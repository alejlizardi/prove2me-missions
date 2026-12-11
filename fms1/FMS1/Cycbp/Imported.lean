/-
# A statement of Part I, transcribed for reference only (NOT used by anything)

Fabian, Morris, Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3
(= Innovations in Graph Theory 3 (2026) 89–126). Labels are v3 labels.

Since 2026-11-25 the headline theorem assumes no statement of Part I (route (c) of Corollary R4.4
never used Lemma 3.5, and Proposition 6.5 was replaced by a proved path proposition; Proposition 6.5
is deliberately not stated anywhere in this project). Lemma 3.5 is kept as a `def … : Prop` only as
a reference; it is not an axiom and no theorem takes it as a hypothesis. Transcription note:
`research/cycbp_lean/TRANSCRIPTION.md` in the Periapsis repository.

Status: 0 `sorry`, 0 `axiom`.
-/
import FMS1.Cycbp.Basic

namespace Cycbp

open SimpleGraph

namespace PartI

/-- **Part I, Lemma 3.5** (main.tex line 337), odd case, restricted to `k ≥ 5`.

Paper: "Let G be a connected graph of order at least k+1 which contains a copy of C_k. The final
graph ⟨G⟩_{C_k} is a clique if k is odd or G is non-bipartite, and a complete bipartite graph if k
is even and G is bipartite."

"Contains a copy of C_k" is: some closed walk of `G` is a cycle of length `k`. "The final graph is
a clique" is: some `G_i` is complete (equivalent, since the process is monotone and stabilises).
Not used anywhere. -/
def Lemma35 : Prop :=
  ∀ (k : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V), Odd k → 5 ≤ k → G.Connected →
    k + 1 ≤ Fintype.card V → (∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = k) →
    ∃ i, proc k G i = ⊤

end PartI

end Cycbp
