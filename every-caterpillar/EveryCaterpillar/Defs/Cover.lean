import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Data.Fintype.Card

/-! Copies through a pair, vertex covers with ranks, exits, and frames: the vocabulary in which the
process on a tree is followed round by round. `T` is the pattern on the vertex set `W`, `G` is a
graph on the host vertex set `V`. -/

namespace EveryCaterpillar

open SimpleGraph

variable {V W : Type*}

/-- `ψ` is a copy of `T` through the pair `xy` over `G`: an injective map of the vertices of `T`
that sends some edge of `T` to `xy` and every edge of `T` to an edge of `G` or to `xy`. -/
def IsCopyThrough (T : SimpleGraph W) (G : SimpleGraph V) (x y : V) (ψ : W → V) : Prop :=
  Function.Injective ψ ∧
    (∀ a b, T.Adj a b → G.Adj (ψ a) (ψ b) ∨ (ψ a = x ∧ ψ b = y) ∨ (ψ a = y ∧ ψ b = x)) ∧
    ∃ a b, T.Adj a b ∧ ψ a = x ∧ ψ b = y

/-- A ranked cover of `T`: a vertex cover `U` with ranks `r u ≥ 1`, such that every `u` in `U` has a
neighbour `x` outside `U` all of whose other neighbours have smaller rank than `u`. -/
structure IsRankedCover (T : SimpleGraph W) (U : Finset W) (r : W → ℕ) : Prop where
  /-- Every edge of `T` has an end in `U`. -/
  cover : T.IsVertexCover (U : Set W)
  /-- Ranks are at least 1. -/
  one_le : ∀ u ∈ U, 1 ≤ r u
  /-- The neighbour outside `U` with all other neighbours of smaller rank. -/
  exit : ∀ u ∈ U, ∃ x, x ∉ U ∧ T.Adj u x ∧ ∀ c, T.Adj x c → c ≠ u → r c < r u

open Classical in
/-- The exits of `u` for the vertex set `U`: the neighbours of `u` in `T` outside `U`. -/
noncomputable def exits [Fintype W] (T : SimpleGraph W) (U : Finset W) (u : W) : Finset W :=
  Finset.univ.filter fun x => T.Adj u x ∧ x ∉ U

/-- `u` has a leaf exit: a neighbour outside `U` whose only neighbour is `u`. -/
def HasLeafExit (T : SimpleGraph W) (U : Finset W) (u : W) : Prop :=
  ∃ q, q ∉ U ∧ T.Adj u q ∧ ∀ c, T.Adj q c → c = u

/-- `u` has no neighbour in `U`. -/
def IsLoneIn (T : SimpleGraph W) (U : Finset W) (u : W) : Prop :=
  ∀ c ∈ U, ¬ T.Adj u c

/-- `φ` frames `U` in `G`: `φ` is injective, every edge of `T` inside `U` goes to an edge of `G`, and
every vertex of `φ(U)` is adjacent in `G` to every vertex of `V` outside `φ(U)`. -/
structure IsFrame (T : SimpleGraph W) (U : Finset W) (φ : W → V) (G : SimpleGraph V) : Prop where
  /-- `φ` is injective. -/
  injective : Function.Injective φ
  /-- Edges of `T` inside `U` go to edges of `G`. -/
  inner : ∀ a ∈ U, ∀ b ∈ U, T.Adj a b → G.Adj (φ a) (φ b)
  /-- All pairs between `φ(U)` and the rest of `V` are edges of `G`. -/
  outer : ∀ u ∈ U, ∀ w, w ∉ φ '' (U : Set W) → G.Adj (φ u) w

/-- `z` is an outside vertex of full degree: `z` is not in `φ(U)` and `z` is adjacent in `G` to all
other vertices. -/
def IsFullOutside (U : Finset W) (φ : W → V) (G : SimpleGraph V) (z : V) : Prop :=
  z ∉ φ '' (U : Set W) ∧ ∀ w, w ≠ z → G.Adj z w

open Classical in
/-- The neighbours of `v` in `G` that lie outside `φ(U)`. -/
noncomputable def outsideNbrs [Fintype V] (U : Finset W) (φ : W → V) (G : SimpleGraph V) (v : V) :
    Finset V :=
  Finset.univ.filter fun w => w ∉ φ '' (U : Set W) ∧ G.Adj v w

end EveryCaterpillar
