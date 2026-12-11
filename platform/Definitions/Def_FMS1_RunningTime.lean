import Definitions.Def_FMS1_HProcess
import Mathlib.Order.Lattice.Nat

/-!
# The running time `τ_H(G)` of the `H`-bootstrap process

Source: main.tex l.141 (Section 1.1, running text):
`τ_H(G) := min {t ∈ ℕ : G_t = G_{t+1}}`, the time at which the process stabilises.

The minimum is taken over `t ≥ 0` (Lean's `ℕ` contains `0`); the paper's later use forces this
reading (Lemma 3.3, l.301, assumes `τ_{C_k}(G) ≥ 1` as a hypothesis, and l.306 writes
`τ_{C_k}(G) ≠ 0`).
-/

namespace FMS1

open SimpleGraph

variable {V W : Type*} [Fintype V]

/-- The set of times `t ≥ 0` at which the `H`-process on `G` does not change in the next step,
`{t ∈ ℕ : G_t = G_{t+1}}` (main.tex l.141), is nonempty: the process only adds edges, so if it
never stopped it would be a strictly increasing sequence of graphs on the finite vertex type `V`,
which is impossible. -/
theorem runningTime_set_nonempty (H : SimpleGraph W) (G : SimpleGraph V) :
    {t : ℕ | hProcess H G t = hProcess H G (t + 1)}.Nonempty := by
  by_contra hne
  have hlt : ∀ t, hProcess H G t < hProcess H G (t + 1) := by
    intro t
    refine lt_of_le_of_ne ?_ (fun h => hne ⟨t, h⟩)
    rw [hProcess, hProcess, Function.iterate_succ_apply']
    exact le_sup_left
  have hsm : StrictMono (hProcess H G) := strictMono_nat_of_lt_succ hlt
  exact not_injective_infinite_finite _ hsm.injective

/-- The running time `τ_H(G)` of the `H`-bootstrap process `(G_i)_{i ≥ 0}` with initial graph `G`
(main.tex l.141): the least time `t ≥ 0` with `G_t = G_{t+1}`, i.e. the time at which the process
stabilises. Written as `sInf` of that set of times; the set is never empty
(`runningTime_set_nonempty`, since `V` is finite), so the junk value `sInf ∅ = 0` never occurs. -/
noncomputable def runningTime (H : SimpleGraph W) (G : SimpleGraph V) : ℕ :=
  sInf {t : ℕ | hProcess H G t = hProcess H G (t + 1)}

end FMS1
