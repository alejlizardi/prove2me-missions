import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup

/-! Linear forests, given by the lists of vertices of their paths. -/

namespace EveryCaterpillar

variable {S : Type*}

/-- `u` and `v` are consecutive in the list `l`, in one order or the other. -/
def Consec (l : List S) (u v : S) : Prop :=
  [u, v] <:+: l ∨ [v, u] <:+: l

/-- The graph `F` is the disjoint union of the paths listed in `P`: the lists are non-empty, every
vertex of `F` occurs exactly once in exactly one list, and two vertices are adjacent in `F` exactly
when they are consecutive in one of the lists. A list with one entry is an isolated vertex. -/
structure IsPathBlocks (F : SimpleGraph S) (P : List (List S)) : Prop where
  /-- No vertex is listed twice. -/
  nodup : P.flatten.Nodup
  /-- Every vertex is listed. -/
  mem : ∀ v, v ∈ P.flatten
  /-- Every list is non-empty. -/
  ne_nil : ∀ l ∈ P, l ≠ []
  /-- Adjacent means consecutive in one of the lists. -/
  adj_iff : ∀ u v, F.Adj u v ↔ ∃ l ∈ P, Consec l u v

end EveryCaterpillar
