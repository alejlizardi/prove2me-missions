/-
# Ends, ports, common intervals and crossing paths (k colours) — definitions

Object: `Rho_Min_Lower_Bound/RM-K/FINDINGS.md`, R1.4 "Setting" (corners, ports, common intervals) on
top of the k-colour object of `RhoMinK.Defs.Basic` (R1.1). Encoding as there: vertices `Fin n`,
colours `Fin k`, `H i : Equiv.Perm (Fin n)` sends a vertex to its position on the Hamiltonian
path of colour `i`.

* `IsEnd H i v`        : `v` is an end (a *corner*) of the Hamiltonian path `H i`: position `0` or
                         `n - 1`.
* `IsInterval H D`     : `D` is a common interval of all the paths `H i`: on every `H i`, the
                         positions of the vertices of `D` are consecutive.
* `IsPort H D i p`     : `(p, i)` is a *port* of `D`: `p ∈ D` and `p` is an end of `H i`
                         restricted to `D` (its position on `H i` is the least or the largest among
                         the vertices of `D`).
* `KCross H p l q`     : the steps of `l` can be given colours, each step an edge of its colour,
                         consecutive colours different, the FIRST colour different from `p` and the
                         LAST colour different from `q` (`p`, `q` : the colour of the edge before and
                         after `l`; `none` = no such edge). One colouring meets all constraints at
                         once. For a single vertex `[v]` it says `p ≠ q` when both are given, i.e. a
                         path entering `v` by colour `i` may leave it by colour `j` iff `i ≠ j`.
                         `KCross H p l none` is `KAlt H p l` (checked in the Stmt file).
* `CrossPath H D p i q j l` : `l` is a PC path inside `D` from `p` to `q` whose first edge is not of
                         colour `i` and whose last edge is not of colour `j`: distinct vertices, all
                         in `D`, first vertex `p`, last vertex `q`, and `KCross H (some i) l (some j)`.
-/
import RhoMinK.Defs.Basic

namespace RhoMinK

variable {k n : ℕ}

/-- `v` is an end of the Hamiltonian path `H i` (position `0` or `n - 1`). -/
def IsEnd (H : Fin k → Equiv.Perm (Fin n)) (i : Fin k) (v : Fin n) : Prop :=
  (H i v).val = 0 ∨ (H i v).val + 1 = n

instance (H : Fin k → Equiv.Perm (Fin n)) (i : Fin k) (v : Fin n) : Decidable (IsEnd H i v) := by
  unfold IsEnd; infer_instance

/-- `D` is a common interval of the paths `H i`: on each path, every vertex lying between two
vertices of `D` is in `D`. -/
def IsInterval (H : Fin k → Equiv.Perm (Fin n)) (D : Finset (Fin n)) : Prop :=
  ∀ i : Fin k, ∀ u ∈ D, ∀ w ∈ D, ∀ v : Fin n, H i u ≤ H i v → H i v ≤ H i w → v ∈ D

instance (H : Fin k → Equiv.Perm (Fin n)) (D : Finset (Fin n)) : Decidable (IsInterval H D) := by
  unfold IsInterval; infer_instance

/-- `(p, i)` is a port of `D`: `p ∈ D` is an end of `H i` restricted to `D`. -/
def IsPort (H : Fin k → Equiv.Perm (Fin n)) (D : Finset (Fin n)) (i : Fin k) (p : Fin n) : Prop :=
  p ∈ D ∧ ((∀ v ∈ D, H i p ≤ H i v) ∨ (∀ v ∈ D, H i v ≤ H i p))

instance (H : Fin k → Equiv.Perm (Fin n)) (D : Finset (Fin n)) (i : Fin k) (p : Fin n) :
    Decidable (IsPort H D i p) := by
  unfold IsPort; infer_instance

/-- `KCross H p l q`: `l` is properly coloured between an edge of colour `p` before it and an edge
of colour `q` after it (`none` = no edge). Each step `u v` gets a colour `c` with `KAdj H c u v`;
`c` differs from the colour before it; at the last vertex the colour before differs from `q`. -/
def KCross (H : Fin k → Equiv.Perm (Fin n)) : Option (Fin k) → List (Fin n) → Option (Fin k) → Prop
  | _, [], _ => True
  | p, [_], q => ∀ c : Fin k, p = some c → q ≠ some c
  | p, u :: v :: l, q => ∃ c : Fin k, p ≠ some c ∧ KAdj H c u v ∧ KCross H (some c) (v :: l) q

instance decKCross (H : Fin k → Equiv.Perm (Fin n)) : ∀ p l q, Decidable (KCross H p l q)
  | _, [], _ => isTrue trivial
  | p, [_], q => inferInstanceAs (Decidable (∀ c : Fin k, p = some c → q ≠ some c))
  | p, u :: v :: l, q =>
    haveI : ∀ c : Fin k, Decidable (KCross H (some c) (v :: l) q) :=
      fun c => decKCross H (some c) (v :: l) q
    inferInstanceAs (Decidable (∃ c : Fin k, p ≠ some c ∧ KAdj H c u v ∧ KCross H (some c) (v :: l) q))

/-- `l` is a PC path inside `D` from `p` to `q` whose first edge is not of colour `i` and whose
last edge is not of colour `j` (for `l = [p]`, `p = q`: this holds iff `i ≠ j`). -/
def CrossPath (H : Fin k → Equiv.Perm (Fin n)) (D : Finset (Fin n)) (p : Fin n) (i : Fin k)
    (q : Fin n) (j : Fin k) (l : List (Fin n)) : Prop :=
  l.Nodup ∧ (∀ v ∈ l, v ∈ D) ∧ l.head? = some p ∧ l.getLast? = some q ∧
    KCross H (some i) l (some j)

instance (H : Fin k → Equiv.Perm (Fin n)) (D : Finset (Fin n)) (p : Fin n) (i : Fin k)
    (q : Fin n) (j : Fin k) (l : List (Fin n)) : Decidable (CrossPath H D p i q j l) := by
  unfold CrossPath; infer_instance

end RhoMinK
