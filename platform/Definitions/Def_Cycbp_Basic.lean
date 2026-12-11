import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- `G` contains a simple path on exactly `k` vertices (that is, `k - 1` edges) from `x` to `y`. -/
def HasKPath (G : SimpleGraph V) (k : ℕ) (x y : V) : Prop :=
  ∃ p : G.Walk x y, p.IsPath ∧ p.length + 1 = k

theorem HasKPath.symm {G : SimpleGraph V} {k : ℕ} {x y : V} (h : HasKPath G k x y) :
    HasKPath G k y x := by
  obtain ⟨p, hp, hl⟩ := h
  exact ⟨p.reverse, hp.reverse, by simpa using hl⟩

/-- One round of the C_k-bootstrap process: `xy` is an edge of `step k G` iff it is an edge of `G`,
or `x ≠ y` and `G` has a simple path on `k` vertices from `x` to `y` (so that adding `xy` completes
a copy of `C_k`). Every such pair is added in the same round. -/
def step (k : ℕ) (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x ≠ y ∧ HasKPath G k x y)
  symm := ⟨fun x y h => by
    rcases h with h | ⟨hne, hp⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm, hp.symm⟩⟩
  loopless := ⟨fun x h => by
    rcases h with h | ⟨hne, _⟩
    · exact G.ne_of_adj h rfl
    · exact hne rfl⟩

/-- The C_k-process: `proc k G i` is the graph `G_i` after `i` rounds, `G_0 = G`. -/
def proc (k : ℕ) (G : SimpleGraph V) (i : ℕ) : SimpleGraph V :=
  (step k)^[i] G

/-- The running time τ_k(G) = min {i : G_i = G_{i+1}}. (For finite `V` the set is nonempty:
`exists_proc_stable`.) -/
noncomputable def runTime (k : ℕ) (G : SimpleGraph V) : ℕ :=
  sInf {i | proc k G i = proc k G (i + 1)}

/-- M_{C_k}(n): the maximum running time over all graphs on `n` labelled vertices. -/
noncomputable def maxRunTime (k n : ℕ) : ℕ :=
  Finset.univ.sup fun G : SimpleGraph (Fin n) => runTime k G

/-- F = F(k−2, k) = k² − 4k + 2, the Frobenius number of ⟨k−2, k⟩ for odd `k`.
(Natural-number subtraction; it is the true value for `k ≥ 4`, see `F_cast`.) -/
def F (k : ℕ) : ℕ := k ^ 2 - 4 * k + 2

/-- r(n,k) = ⌈log_{k−1}(n + F)⌉, as the least `ρ` with `n + F ≤ (k−1)^ρ` (`Nat.clog`; see `r_le_iff`).
`LogForm.lean` proves `r n k = ⌈Real.logb (k−1) (n+F)⌉₊`, the literal formula. -/
def r (n k : ℕ) : ℕ := Nat.clog (k - 1) (n + F k)

/-! ### Basic facts about the definitions -/

end Cycbp
