/-
# u–v paths, edge use, and the 11-vertex gadget G₁ of Theorem TOWER — definitions

Object: `Rho_Min_Lower_Bound/RM-K/FINDINGS.md`, R1.6 "The gadget G₁" and "Fact G", on top of the
k-colour object of `RhoMinK.Defs.Basic` (R1.1). Encoding as there: vertices `Fin n`, colours
`Fin k` (the corpus's colour `i`, 1-based, is `i - 1` here), `H i : Equiv.Perm (Fin n)` sends a
vertex to its position on the Hamiltonian path of colour `i`.

* `IsUVPC H u v l`  : `l` is a PC path (`IsKPC`, R1.1) from `u` to `v`: its first vertex is `u`
                      and its last vertex is `v`. The crossing number `c` of R1.2/R1.6 ("the
                      largest number of vertices of a PC u–v path") is the largest `l.length` of
                      such an `l`. (A path from `v` to `u` is the reverse of one from `u` to `v`.)
* `UsesEdge l a b`  : the path `l` uses the pair `{a, b}` as one of its steps: `a`, `b` are
                      consecutive in `l`, in either order (`[a, b]` or `[b, a]` is a contiguous
                      sublist of `l`). Which colour the step is given does not matter.
* `G1`              : the gadget G₁ of R1.6 on the 11 vertices `0, …, 10`:
                        colour 0 (H₁) visits 0,1,2,9,3,4,5,10,6,7,8
                        colour 1 (H₂) visits 0,4,10,5,3,1,9,2,6,7,8
                        colour 2 (H₃) visits 0,7,2,9,1,3,4,5,10,6,8
                      (`g1Order i` is the visiting order, `g1Pos i` its inverse, vertex ↦
                      position; the two `decide` obligations only certify that they are inverse.)
                      u = 0 and v = 8 are the common ends; X = {2, 9} and Y = {5, 10} are
                      consecutive in all three orders (tripled common edges).
* `FactG`           : Fact G of R1.6: no PC path of G₁ from 0 to 8 uses both X and Y.
-/
import RhoMinK.Defs.Basic
import Mathlib.Data.Fin.VecNotation

namespace RhoMinK

variable {k n : ℕ}

/-- `l` is a PC path from `u` to `v` (first vertex `u`, last vertex `v`). -/
def IsUVPC (H : Fin k → Equiv.Perm (Fin n)) (u v : Fin n) (l : List (Fin n)) : Prop :=
  IsKPC H l ∧ l.head? = some u ∧ l.getLast? = some v

instance (H : Fin k → Equiv.Perm (Fin n)) (u v : Fin n) (l : List (Fin n)) :
    Decidable (IsUVPC H u v l) := by
  unfold IsUVPC; infer_instance

/-- The path `l` has `a`, `b` as consecutive vertices (in either order): it uses the pair `{a, b}`
as a step. -/
def UsesEdge {α : Type*} (l : List α) (a b : α) : Prop :=
  [a, b] <:+: l ∨ [b, a] <:+: l

instance {α : Type*} [DecidableEq α] (l : List α) (a b : α) : Decidable (UsesEdge l a b) := by
  unfold UsesEdge; infer_instance

/-- The visiting orders of the three Hamiltonian paths of G₁ (colour `i` = the corpus's H_{i+1}). -/
def g1Order : Fin 3 → Fin 11 → Fin 11 :=
  ![![0, 1, 2, 9, 3, 4, 5, 10, 6, 7, 8],
    ![0, 4, 10, 5, 3, 1, 9, 2, 6, 7, 8],
    ![0, 7, 2, 9, 1, 3, 4, 5, 10, 6, 8]]

/-- The positions (vertex ↦ position), the inverse of `g1Order`. -/
def g1Pos : Fin 3 → Fin 11 → Fin 11 :=
  ![![0, 1, 2, 4, 5, 6, 8, 9, 10, 3, 7],
    ![0, 5, 7, 4, 1, 3, 8, 9, 10, 6, 2],
    ![0, 4, 2, 5, 6, 7, 9, 1, 10, 3, 8]]

/-- The gadget G₁ of RM-K R1.6: three Hamiltonian paths on `Fin 11` with common ends 0 and 8. -/
def G1 : Fin 3 → Equiv.Perm (Fin 11) := fun i =>
  { toFun := g1Pos i
    invFun := g1Order i
    left_inv := fun x => (by decide : ∀ i x, g1Order i (g1Pos i x) = x) i x
    right_inv := fun x => (by decide : ∀ i x, g1Pos i (g1Order i x) = x) i x }

/-- **Fact G** (RM-K R1.6): no PC path of G₁ from `u = 0` to `v = 8` uses both tripled edges
`X = {2, 9}` and `Y = {5, 10}`. -/
def FactG : Prop :=
  ∀ l : List (Fin 11), IsUVPC G1 0 8 l → ¬ (UsesEdge l 2 9 ∧ UsesEdge l 5 10)

end RhoMinK
