import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Lattice.Fold

namespace RhoMinK

variable {k n : ℕ}

/-- Edge of colour `i` in the union of `k` Hamiltonian paths on the vertex set `Fin n`.
The family `H : Fin k → Equiv.Perm (Fin n)` encodes the `k` Hamiltonian paths: `H i` sends a
vertex to its position on the path of colour `i`, so that path visits
`(H i)⁻¹ 0, (H i)⁻¹ 1, …, (H i)⁻¹ (n - 1)` in this order. `KAdj H i u v` holds when `u` and `v`
are consecutive on the path of colour `i`, i.e. their positions on it differ by exactly one. -/
def KAdj (H : Fin k → Equiv.Perm (Fin n)) (i : Fin k) (u v : Fin n) : Prop :=
  (H i u).val + 1 = (H i v).val ∨ (H i v).val + 1 = (H i u).val

instance (H : Fin k → Equiv.Perm (Fin n)) (i : Fin k) (u v : Fin n) : Decidable (KAdj H i u v) := by
  unfold KAdj; infer_instance

/-- `KAlt H p l`: the list of vertices `l` can be walked with a proper colouring. Every step
`u → v` of `l` is given a colour `c` such that `u`, `v` are joined by an edge of colour `c`
(`KAdj H c u v`), and the colour given to a step differs from the colour given to the step before
it. The argument `p` is the colour of the step before the first step of `l` (`none`: no
constraint on the first step). Lists with at most one vertex satisfy it. A pair of vertices that is
an edge in several colours may be used with any of them. Repeated vertices are not excluded
here. -/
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

/-- A PC (properly coloured) path of the union of the `k` Hamiltonian paths `H`: a list of
distinct vertices in which consecutive vertices are joined by an edge of a chosen colour and
consecutive chosen colours are different (`KAlt H none l`). Its number of vertices is
`l.length`. -/
def IsKPC (H : Fin k → Equiv.Perm (Fin n)) (l : List (Fin n)) : Prop := l.Nodup ∧ KAlt H none l

instance (H : Fin k → Equiv.Perm (Fin n)) (l : List (Fin n)) : Decidable (IsKPC H l) := by
  unfold IsKPC; infer_instance

/-- ρ(H_1, …, H_k): the largest number `m ≤ n` of vertices of a PC path of the union of the `k`
Hamiltonian paths `H` (a PC path with `m` vertices is written as `List.ofFn f` for a function
`f : Fin m → Fin n`). -/
def rhoK (H : Fin k → Equiv.Perm (Fin n)) : ℕ :=
  Nat.findGreatest (fun m => ∃ f : Fin m → Fin n, IsKPC H (List.ofFn f)) n

/-- ρ_min^{(k)}(n): the minimum of `rhoK H` over all `k`-tuples `H` of Hamiltonian paths on the
vertex set `Fin n`, that is, the largest number of vertices of a PC path that is present in the
union of every `k` Hamiltonian paths on `n` vertices. -/
def rhoMinK (k n : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin k → Equiv.Perm (Fin n))).inf' Finset.univ_nonempty rhoK

end RhoMinK
