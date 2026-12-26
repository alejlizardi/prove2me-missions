import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Infix

namespace RhoMinK

/-- A `k`-block, given by data: a number of vertices `size` (the vertices are the natural numbers
`0, …, size - 1`) and, for every colour `c : Fin k`, a list `path c` meant as the visiting order
of the Hamiltonian path of colour `c`. That the data really form a block is the separate
condition `IsBlock`. -/
structure Blk (k : ℕ) where
  size : ℕ
  path : Fin k → List ℕ

variable {k j : ℕ}

/-- `B` is a block: it has at least two vertices, and for every colour `c` the list `B.path c`
contains each of `0, …, B.size - 1` exactly once (it is a permutation of `List.range B.size`),
begins with `0` and ends with `B.size - 1`. So every colour is a Hamiltonian path of the vertex
set from the terminal `u = 0` to the terminal `v = B.size - 1`. -/
def IsBlock (B : Blk k) : Prop :=
  2 ≤ B.size ∧ ∀ c : Fin k, (B.path c).Perm (List.range B.size) ∧
    (B.path c).head? = some 0 ∧ (B.path c).getLast? = some (B.size - 1)

instance (B : Blk k) : Decidable (IsBlock B) := by unfold IsBlock; infer_instance

/-- `a`, `b` are consecutive entries of the list `P`, in either order (`[a, b]` or `[b, a]` is a
contiguous sublist of `P`): `{a, b}` is an edge of the path `P`. -/
def ladj (P : List ℕ) (a b : ℕ) : Prop := [a, b] <:+: P ∨ [b, a] <:+: P

instance (P : List ℕ) (a b : ℕ) : Decidable (ladj P a b) := by unfold ladj; infer_instance

/-- Proper colouring of a walk for a coloured adjacency `A` on `ℕ` (`A c a b`: `{a, b}` is an edge
of colour `c`, for `j` colours). `NAlt A p l` holds when every step `u → v` of the list `l` can be
given a colour `c` with `A c u v`, the colour given to each step being different from the colour
given to the step before it; `p` is the colour of a step before the first step of `l` (`none`: no
constraint on the first step). Lists with at most one entry satisfy it. Repeated vertices are not
excluded here. -/
def NAlt (A : Fin j → ℕ → ℕ → Prop) : Option (Fin j) → List ℕ → Prop
  | _, [] => True
  | _, [_] => True
  | p, u :: v :: l => ∃ c : Fin j, p ≠ some c ∧ A c u v ∧ NAlt A (some c) (v :: l)

instance decNAlt (A : Fin j → ℕ → ℕ → Prop) [∀ c a b, Decidable (A c a b)] :
    ∀ p l, Decidable (NAlt A p l)
  | _, [] => isTrue trivial
  | _, [_] => isTrue trivial
  | p, u :: v :: l =>
    haveI : ∀ c : Fin j, Decidable (NAlt A (some c) (v :: l)) := fun c => decNAlt A (some c) (v :: l)
    inferInstanceAs (Decidable (∃ c : Fin j, p ≠ some c ∧ A c u v ∧ NAlt A (some c) (v :: l)))

/-- A PC (properly coloured) path of the coloured adjacency `A`: a list without repeated entries
that satisfies `NAlt A none`. Its number of vertices is the length of the list. -/
def NPC (A : Fin j → ℕ → ℕ → Prop) (l : List ℕ) : Prop := l.Nodup ∧ NAlt A none l

instance (A : Fin j → ℕ → ℕ → Prop) [∀ c a b, Decidable (A c a b)] (l : List ℕ) :
    Decidable (NPC A l) := by unfold NPC; infer_instance

/-- The coloured multigraph G(B) of a block: `{a, b}` is an edge of colour `c` iff `a`, `b` are
consecutive on the path of colour `c`. -/
def blkAdj (B : Blk k) (c : Fin k) (a b : ℕ) : Prop := ladj (B.path c) a b

instance (B : Blk k) (c : Fin k) (a b : ℕ) : Decidable (blkAdj B c a b) := by
  unfold blkAdj; infer_instance

/-- c(B) ≤ b (crossing number): every PC path of G(B) that begins at the terminal `0` and ends at
the terminal `B.size - 1` has at most `b` vertices. -/
def CLe (B : Blk k) (b : ℕ) : Prop :=
  ∀ l : List ℕ, NPC (blkAdj B) l → l.head? = some 0 → l.getLast? = some (B.size - 1) →
    l.length ≤ b

/-- c′(B) ≤ b: every PC path of G(B) from `0` to `B.size - 1` whose first edge is not given the
colour `0` (the door colour) has at most `b` vertices. The condition on the first edge is written
as properness after an imagined previous step of colour `0`: `NAlt (blkAdj B) (some c0) l` with
`c0.val = 0`. -/
def CPLe (B : Blk k) (b : ℕ) : Prop :=
  ∀ l : List ℕ, l.Nodup → (∃ c0 : Fin k, c0.val = 0 ∧ NAlt (blkAdj B) (some c0) l) →
    l.head? = some 0 → l.getLast? = some (B.size - 1) → l.length ≤ b

/-- L(B) ≤ b: every PC path of G(B) that has a terminal (`0` or `B.size - 1`) as its first or as
its last vertex has at most `b` vertices. -/
def LLe (B : Blk k) (b : ℕ) : Prop :=
  ∀ l : List ℕ, NPC (blkAdj B) l →
    (l.head? = some 0 ∨ l.getLast? = some 0 ∨ l.head? = some (B.size - 1) ∨
      l.getLast? = some (B.size - 1)) → l.length ≤ b

/-- ρ(B) ≤ b: every PC path of G(B) has at most `b` vertices. -/
def RhoLe (B : Blk k) (b : ℕ) : Prop :=
  ∀ l : List ℕ, NPC (blkAdj B) l → l.length ≤ b

/-- The block E: two vertices `0`, `1`, and every colour is the path `0, 1` (one edge carrying all
`k` colours). -/
def E (k : ℕ) : Blk k := ⟨2, fun _ => [0, 1]⟩

/-- The series B₁ · B₂ of two blocks: the last vertex of B₁ is identified with the first vertex of
B₂. The vertices of B₁ keep their names, a vertex `w` of B₂ is renamed `w + (B₁.size - 1)`, and the
path of colour `c` is the path of colour `c` of B₁ followed by the renamed path of colour `c` of
B₂ without its first vertex. It has `B₁.size + B₂.size - 1` vertices. -/
def series (B₁ B₂ : Blk k) : Blk k where
  size := B₁.size + B₂.size - 1
  path c := B₁.path c ++ ((B₂.path c).map (· + (B₁.size - 1))).tail

/-- The substitution D[B]: the two vertices `1`, `2` of D (the slot) are replaced by the block B.
Each path of D is rewritten entry by entry: `0` stays `0`; the entry `1` is replaced by the path of
the same colour of B with every vertex `w` renamed `w + 1` (so the first vertex of B takes the
place of `1`); the entry `2` is deleted; every other entry `w` (`w ≥ 3`) is renamed
`w + B.size - 2`. When `1`, `2` are consecutive in this order in every path of D, the result is D
with the slot edge replaced by B (first vertex of B at `1`, last vertex of B at `2`). It has
`D.size + B.size - 2` vertices. -/
def subst (D B : Blk k) : Blk k where
  size := D.size + B.size - 2
  path c := (D.path c).flatMap fun w =>
    if w = 1 then (B.path c).map (· + 1)
    else if w = 2 then []
    else [if w = 0 then 0 else w + B.size - 2]

end RhoMinK
