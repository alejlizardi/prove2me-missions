import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Set.Card
import Mathlib.Order.Bounds.Basic


namespace EveryCaterpillar

open SimpleGraph

variable {W : Type*}

/-- A leaf of the tree `T`: a vertex with at most one neighbour. In a tree on at least two vertices
this is a vertex with exactly one neighbour. The only vertex of the one-vertex tree counts as a
leaf, so a non-leaf vertex always has at least two neighbours. -/
def IsLeaf (T : SimpleGraph W) (w : W) : Prop :=
  (T.neighborSet w).Subsingleton

/-- The list of vertices `v 0, ..., v (k-1)` (the source's `v_1, ..., v_k`) is a spine of `T`:
`T` is a tree, `k ≥ 1`, the `v i` are different, they are exactly the non-leaf vertices of `T`, and
they induce a path in this order: `v i` and `v j` are adjacent in `T` exactly when `i` and `j` are
consecutive. The spine read backwards is a spine as well. -/
structure IsSpine [Finite W] (T : SimpleGraph W) {k : ℕ} (v : Fin k → W) : Prop where
  /-- `T` is a tree. -/
  isTree : T.IsTree
  /-- The spine has at least one vertex. -/
  one_le : 1 ≤ k
  /-- The spine vertices are different. -/
  injective : Function.Injective v
  /-- The spine vertices are exactly the non-leaf vertices. -/
  mem_range_iff : ∀ w, w ∈ Set.range v ↔ ¬ IsLeaf T w
  /-- The spine vertices induce a path, in the order of the list. -/
  adj_iff : ∀ i j, T.Adj (v i) (v j) ↔ (pathGraph k).Adj i j

/-- `T` is a caterpillar whose spine has `k` vertices. `k = 1` is the star, `k = 2` the double
star. The number `k` is determined by `T`: it is the number of non-leaf vertices. -/
def IsCaterpillarOfSpine [Finite W] (T : SimpleGraph W) (k : ℕ) : Prop :=
  ∃ v : Fin k → W, IsSpine T v

/-- `T` is a caterpillar: a tree whose non-leaf vertices induce a path `v_1 ... v_k` with
`k ≥ 1`. Stars (with at least two leaves) are included, as `k = 1`. Trees on one or two vertices
are not included, since they have no non-leaf vertex. -/
def IsCaterpillar [Finite W] (T : SimpleGraph W) : Prop :=
  ∃ k, IsCaterpillarOfSpine T k

/-- The number of leaves adjacent to the vertex `w`. At a spine vertex `v_i` this is `l_i`. -/
noncomputable def leafCount [Finite W] (T : SimpleGraph W) (w : W) : ℕ :=
  {u | T.Adj w u ∧ IsLeaf T u}.ncard

/-- A vertex is hairy if at least one leaf is adjacent to it (`l_i ≥ 1`); used for spine
vertices. -/
def IsHairy [Finite W] (T : SimpleGraph W) (w : W) : Prop :=
  1 ≤ leafCount T w

/-- A vertex is bald if no leaf is adjacent to it (`l_i = 0`); used for spine vertices. -/
def IsBald [Finite W] (T : SimpleGraph W) (w : W) : Prop :=
  leafCount T w = 0

/-- A full caterpillar: every spine vertex is hairy (`l_i ≥ 1` for every `i`). -/
def IsFullCaterpillar [Finite W] (T : SimpleGraph W) : Prop :=
  ∃ (k : ℕ) (v : Fin k → W), IsSpine T v ∧ ∀ i, IsHairy T (v i)

/-- A bald run of length `b` on the spine `v`, starting at position `a` (positions count from `0`):
the `b ≥ 1` consecutive spine vertices at positions `a, ..., a + b - 1` are bald, and the run is
maximal: the spine vertex just before it and the one just after it, where they exist, are hairy. -/
def IsBaldRun [Finite W] (T : SimpleGraph W) {k : ℕ} (v : Fin k → W) (a b : ℕ) : Prop :=
  1 ≤ b ∧ a + b ≤ k ∧
    (∀ i : Fin k, a ≤ i.val → i.val < a + b → IsBald T (v i)) ∧
    (∀ i : Fin k, i.val + 1 = a ∨ i.val = a + b → IsHairy T (v i))

/-- `m` is `l_min`, the least of the leaf counts `l_i` along the spine `v`. -/
def IsMinLeafCount [Finite W] (T : SimpleGraph W) {k : ℕ} (v : Fin k → W) (m : ℕ) : Prop :=
  IsLeast (Set.range fun i => leafCount T (v i)) m

end EveryCaterpillar
