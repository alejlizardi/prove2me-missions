import EveryCaterpillar.Defs.Cover
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-! The caterpillar with given leaf counts, as a concrete graph, and its explicit cover. Positions on
the spine count from `0`: position `i` is the source's `v_{i+1}`, and `l i` is its number of
leaves. Only `l 0, ..., l (k-1)` matter. -/

namespace EveryCaterpillar

open SimpleGraph

/-- The vertices of the caterpillar: the spine vertices `inl i` with `i < k`, and for each `i` the
leaves `inr ⟨i, m⟩` with `m < l i`. -/
abbrev CatVert (k : ℕ) (l : ℕ → ℕ) : Type :=
  Fin k ⊕ (Σ i : Fin k, Fin (l i))

/-- Adjacency in the caterpillar: consecutive spine vertices, and a spine vertex with each of its
own leaves. -/
def catAdj {k : ℕ} {l : ℕ → ℕ} : CatVert k l → CatVert k l → Prop
  | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .inl i, .inr x => x.1 = i
  | .inr x, .inl i => x.1 = i
  | .inr _, .inr _ => False

/-- The caterpillar with spine `0, ..., k-1` and `l i` leaves at the spine vertex `i`. -/
def Cat (k : ℕ) (l : ℕ → ℕ) : SimpleGraph (CatVert k l) where
  Adj := catAdj
  symm := ⟨by rintro (i | x) (j | y) h <;> simp only [catAdj] at h ⊢ <;> first | exact h | omega⟩
  loopless := ⟨by rintro (i | x) h <;> simp only [catAdj] at h; omega⟩

/-- The distance from position `i` back to the last position with a leaf: `0` if `l i ≥ 1`, and one
more than at the position before if `l i = 0`. (At position `0` it is `0`.) -/
def gap (l : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if l (i + 1) = 0 then gap l i + 1 else 0

/-- The explicit cover: the spine vertices whose distance back to the last hairy one is even. -/
def catCover (k : ℕ) (l : ℕ → ℕ) : Finset (CatVert k l) :=
  (Finset.univ.filter fun i : Fin k => Even (gap l i)).map Function.Embedding.inl

/-- The rank of a spine vertex: `1` plus half of its distance back to the last hairy one. Leaves get
the value `0`, which is never used. -/
def catRank {k : ℕ} (l : ℕ → ℕ) : CatVert k l → ℕ
  | .inl i => 1 + gap l i / 2
  | .inr _ => 0

/-- The number of cover vertices without a leaf: positions whose distance `gap` is even and at least
`2`. -/
def baldCount (k : ℕ) (l : ℕ → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin k => 2 ≤ gap l i ∧ Even (gap l i)).card

/-- Case H: some maximal run of positions without leaves has even length (its last position `i` has
even distance `gap l i ≥ 2`, and position `i + 1` has a leaf), or some spine vertex with a leaf has at
most two exits. -/
def CaseH (k : ℕ) (l : ℕ → ℕ) : Prop :=
  (∃ i, i + 1 < k ∧ 2 ≤ gap l i ∧ Even (gap l i) ∧ 1 ≤ l (i + 1)) ∨
    ∃ i : Fin k, 1 ≤ l i ∧ (exits (Cat k l) (catCover k l) (.inl i)).card ≤ 2

end EveryCaterpillar
