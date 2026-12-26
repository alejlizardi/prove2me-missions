/-
# ρ^{(k)}: longest properly coloured path in the union of k Hamiltonian paths — definitions

Object: `Rho_Min_Lower_Bound/RM-K/FINDINGS.md`, R1.1 "Object".

  V a set of n vertices; H_1, …, H_k Hamiltonian paths on V (H_i is colour i); G the coloured
  multigraph with the edges of all H_i. A PC path is a vertex-simple path with a colour chosen on
  each of its edges (a colour carried by that pair) such that consecutive edges get different
  colours. ρ(H_1..H_k) = largest number of vertices of a PC path; ρ_min^{(k)}(n) = minimum over
  all k-tuples on n vertices.

Encoding.
* Vertices are `Fin n`; colours are `Fin k` (colour `i` of the corpus, 1-based, is `i - 1` here).
* A Hamiltonian path on `Fin n` is given by a permutation `τ : Equiv.Perm (Fin n)` read as
  "vertex ↦ its position on the path": the path visits `τ⁻¹ 0, τ⁻¹ 1, …, τ⁻¹ (n-1)`. Every
  Hamiltonian path (with a chosen direction) arises from exactly one `τ`; the edge set does not
  depend on the direction. A k-tuple of Hamiltonian paths is `H : Fin k → Equiv.Perm (Fin n)`,
  with no normalisation (H 0 is NOT assumed to be the identity).
* `KAdj H i u v` : `{u, v}` is an edge of colour `i`, i.e. `u`, `v` are consecutive on `H i`.
  This is literally `RhoMin.VAdj (H i) u v` of the two-colour library, and `RhoMin.PAdj` is the
  case `H i = 1` (the identity), so `H = ![1, σ]` is the two-colour graph `H_σ` of `RhoMinLean`.
* `KAlt H p l` : consecutive vertices of `l` are joined by edges with chosen colours, every chosen
  colour differs from the previous one; `p` is the colour of the previous edge (`none` at the start).
  A pair carried by several colours may be used in any of them.
* `IsKPC H l` : `l` is a PC path: no repeated vertex and `KAlt H none l`.
* `rhoK H`    : ρ(H_1..H_k), the largest number of vertices of a PC path (a list `List.ofFn f`
  of `m` vertices, `f : Fin m → Fin n`; `m ≤ n` since the vertices are distinct).
* `rhoMinK k n` : ρ_min^{(k)}(n), the minimum of `rhoK` over all `H : Fin k → Equiv.Perm (Fin n)`.

Everything is computable: `#eval rhoMinK k n` is the definition itself (feasible for tiny n only).
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Lattice.Fold

namespace RhoMinK

variable {k n : ℕ}

/-- Edge of colour `i`: `u`, `v` are consecutive on the Hamiltonian path `H i`
(`H i` sends a vertex to its position on that path). -/
def KAdj (H : Fin k → Equiv.Perm (Fin n)) (i : Fin k) (u v : Fin n) : Prop :=
  (H i u).val + 1 = (H i v).val ∨ (H i v).val + 1 = (H i u).val

instance (H : Fin k → Equiv.Perm (Fin n)) (i : Fin k) (u v : Fin n) : Decidable (KAdj H i u v) := by
  unfold KAdj; infer_instance

/-- `KAlt H p l`: every step of `l` is an edge of some colour `c`, and the colour chosen for a step
differs from the colour chosen for the step before (`p` is the colour of the step before `l`;
`none` = no step before). -/
def KAlt (H : Fin k → Equiv.Perm (Fin n)) : Option (Fin k) → List (Fin n) → Prop
  | _, [] => True
  | _, [_] => True
  | p, u :: v :: l => ∃ c : Fin k, p ≠ some c ∧ KAdj H c u v ∧ KAlt H (some c) (v :: l)

instance decKAlt (H : Fin k → Equiv.Perm (Fin n)) : ∀ p l, Decidable (KAlt H p l)
  | _, [] => isTrue trivial
  | _, [_] => isTrue trivial
  | p, u :: v :: l =>
    haveI : ∀ c : Fin k, Decidable (KAlt H (some c) (v :: l)) := fun c => decKAlt H (some c) (v :: l)
    inferInstanceAs (Decidable (∃ c : Fin k, p ≠ some c ∧ KAdj H c u v ∧ KAlt H (some c) (v :: l)))

/-- A PC (properly coloured) path of the union of the `k` Hamiltonian paths `H`: distinct vertices,
consecutive ones joined by an edge of a chosen colour, consecutive chosen colours different. -/
def IsKPC (H : Fin k → Equiv.Perm (Fin n)) (l : List (Fin n)) : Prop := l.Nodup ∧ KAlt H none l

instance (H : Fin k → Equiv.Perm (Fin n)) (l : List (Fin n)) : Decidable (IsKPC H l) := by
  unfold IsKPC; infer_instance

/-- ρ(H_1..H_k): the largest number of vertices of a PC path. -/
def rhoK (H : Fin k → Equiv.Perm (Fin n)) : ℕ :=
  Nat.findGreatest (fun m => ∃ f : Fin m → Fin n, IsKPC H (List.ofFn f)) n

/-- ρ_min^{(k)}(n): the minimum of ρ over all k-tuples of Hamiltonian paths on `Fin n`. -/
def rhoMinK (k n : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin k → Equiv.Perm (Fin n))).inf' Finset.univ_nonempty rhoK

end RhoMinK
