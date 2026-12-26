import Definitions.Def_RhoMinK_Block
import Mathlib.Data.Fin.VecNotation

namespace RhoMinK

variable {k : ℕ}

/-- The list `l` has `a`, `b` as consecutive entries, in either order (`[a, b]` or `[b, a]` is a
contiguous sublist of `l`): a path `l` uses the pair `{a, b}` as one of its steps. -/
def UsesEdge {α : Type*} (l : List α) (a b : α) : Prop :=
  [a, b] <:+: l ∨ [b, a] <:+: l

instance {α : Type*} [DecidableEq α] (l : List α) (a b : α) : Decidable (UsesEdge l a b) := by
  unfold UsesEdge; infer_instance

/-- The coloured multigraph G⁺(D), with `k + 1` colours, of a block `D` with `k` colours: for a
colour index `c < k` its edges of colour `c` are those of G(D) (consecutive pairs of `D.path c`);
the extra colour (index `k`) is put on every edge of the path of colour `0` (the door path) except
the pair `{0, 1}` (the door). -/
def plusAdj (D : Blk k) (c : Fin (k + 1)) (a b : ℕ) : Prop :=
  if h : c.val < k then ladj (D.path ⟨c.val, h⟩) a b
  else (∃ c0 : Fin k, c0.val = 0 ∧ ladj (D.path c0) a b) ∧ ¬ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))

instance (D : Blk k) (c : Fin (k + 1)) (a b : ℕ) : Decidable (plusAdj D c a b) := by
  unfold plusAdj; infer_instance

/-- Property (G3) of a block `D`: every PC path of G⁺(D) (`plusAdj D`) that begins at `0`, ends at
`D.size - 1`, and contains the vertices `1` and `2` consecutively (in either order) begins with
`0, 1, 2`. -/
def G3 (D : Blk k) : Prop :=
  ∀ l : List ℕ, NPC (plusAdj D) l → l.head? = some 0 → l.getLast? = some (D.size - 1) →
    UsesEdge l 1 2 → [0, 1, 2] <+: l

/-- `D` is a door gadget (strong form) with `k` colours, with its vertices numbered along the
door path. It requires: `k ≥ 2`; `D` has at least `4` vertices and is a block (`IsBlock`, so the
terminals are `u = 0` and `v = D.size - 1`); the path of colour `0` (the door colour) is
`0, 1, 2, …, D.size - 1`; (G1) every path contains `1, 2` consecutively in this order (the slot
`x₀ = 1`, `x₁ = 2`); (G2) the pair `{0, 1}` (the door) is an edge of no colour other than `0`;
and (G3) (`G3 D`). -/
def IsDoor (D : Blk k) : Prop :=
  2 ≤ k ∧ 4 ≤ D.size ∧ IsBlock D ∧
  (∀ c : Fin k, c.val = 0 → D.path c = List.range D.size) ∧
  (∀ c : Fin k, [1, 2] <:+: D.path c) ∧
  (∀ c : Fin k, c.val ≠ 0 → ¬ ladj (D.path c) 0 1) ∧
  G3 D

/-- The doubling map Φ, computed from the lists of any block data: from data `D` with `k` colours
and `m = D.size`, block data with `k + 1` colours and size `2 * m - 1`. The result is a block, and
is the map Φ, when `D` is a door gadget numbered along its door path (`IsDoor D`); for other data,
even for a block, it need not be a block (for example `phi (E 2)`). For such a door gadget the
vertices of the result are: `0`; an inner copy of `D`, whose vertex `w ≥ 1` is named `w` and whose
vertex `0` is named `m`; a new vertex `m + 1`; and the vertices `w ≥ 3` of an outer copy of `D`,
named `w + m - 1`.
* Colour `0` (the new door colour) is the path `0, 1, …, 2 * m - 2`.
* Colour `c + 1` (for a colour `c` of `D`) is obtained from the path of colour `c` of `D` (read
  as the outer copy) entry by entry: `0` stays `0`; the entry `1` is replaced by the whole path of
  colour `c` of `D` read in the inner copy (its `0` renamed `m`, other entries unchanged), followed
  by the new vertex `m + 1`; the entry `2` is deleted; every other entry `w` becomes `w + m - 1`. -/
def phi (D : Blk k) : Blk (k + 1) where
  size := 2 * D.size - 1
  path := Fin.cases (List.range (2 * D.size - 1)) fun c =>
    (D.path c).flatMap fun w =>
      if w = 1 then (D.path c).map (fun x => if x = 0 then D.size else x) ++ [D.size + 1]
      else if w = 2 then []
      else [if w = 0 then 0 else w + D.size - 1]

/-- The two-colour door gadget D₂ on the vertices `0, …, 4`: colour `0` is the path
`0, 1, 2, 3, 4` and colour `1` is the path `0, 3, 1, 2, 4`. -/
def D2 : Blk 2 := ⟨5, ![[0, 1, 2, 3, 4], [0, 3, 1, 2, 4]]⟩

/-- The door gadgets D_k: `doorK 2 = D₂` and `doorK (k + 1) = Φ(doorK k)` for `k ≥ 2`. The values
`doorK 0` and `doorK 1` are placeholders (no vertices); no statement about door gadgets or about
the class 𝒯_k uses them (they only enter `InT` at `k = 0, 1`, about which nothing is stated). -/
def doorK : (k : ℕ) → Blk k
  | 0 => ⟨0, fun _ => []⟩
  | 1 => ⟨0, fun _ => []⟩
  | 2 => D2
  | k + 3 => phi (doorK (k + 2))

/-- The node operation N(B₁, B₂) = D[B₁ · D[B₂]] (substitution `subst` and series `series`). -/
def nodeN (D B₁ B₂ : Blk k) : Blk k := subst D (series B₁ (subst D B₂))

/-- `InT k B h`: `B` belongs to the class 𝒯_k with height `h`. The class is generated from the
block `E k` (height `0`) by the operation N(B₁, B₂) = `nodeN (doorK k) B₁ B₂`, whose height is one
more than the larger of the heights of `B₁` and `B₂`. -/
inductive InT (k : ℕ) : Blk k → ℕ → Prop
  | leaf : InT k (E k) 0
  | node {B₁ B₂ : Blk k} {h₁ h₂ : ℕ} :
      InT k B₁ h₁ → InT k B₂ h₂ → InT k (nodeN (doorK k) B₁ B₂) (max h₁ h₂ + 1)

end RhoMinK
