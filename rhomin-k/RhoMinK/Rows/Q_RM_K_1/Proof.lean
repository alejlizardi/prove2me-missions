/-
# Q-RM-K.1 — proof (Theorem TOWER)

Written proof: `RM-K/FINDINGS.md#R1.6` (gadget G₁, Fact G, the tower, Lemmas B and C, the
recurrences, Lemma SER, Theorem TOWER).

* **Fact G** (`factG`, and the mirror image from 8 to 0 in `factG_both`): a depth-first search
  `chk` over the PC paths of G₁ from one end, with a soundness lemma `chk_sound` (every PC path
  from `s` to `t` is explored, and the search checks that none uses both `X` and `Y`). The search
  itself is run by the kernel (`decide +kernel`, `chk08`, `chk80`); no `native_decide`.
* **The substitution step** (`good_step`). For any two systems `A` (on `Fin a`) and `B` (on
  `Fin b`) of three Hamiltonian paths with common ends and bounds `c ≤ L`, `ρ` (`Bnd`: every PC
  path `≤ ρ`, with an end at `u` or `v` `≤ L`, both ends in `{u, v}` `≤ c`), G₁ with `X` replaced
  by `A` and `Y` by `B` is a system on `Fin (a + b + 7)` with bounds `c + 9`, `L + c + 8`,
  `max ρ (2L + c + 7)` — exactly the recurrences of R1.6. Construction on the vertex type
  `Fin 7 ⊕ (Fin a ⊕ Fin b)` by explicit positions (`spos`; colour `i` runs through a block
  forwards or backwards as in R1.6), relabelled to `Fin (a + b + 7)` (`posE`, `Hs`).
  `step_cases`: every edge lies inside a block, or is an edge of G₁ between host vertices with
  an outside end (`emb` sends outside vertices to themselves and corners to 2, 9, 5, 10).
  Lemma B is `RhoMinK.block_count` (Support/GPath: split the path at the block's corners; a
  corner-free piece is wholly inside or wholly outside), Lemma C is `RhoMinK.galt_proj`
  (Support/GPath: the projection `filterMap emb` is a PC path of G₁, recoloured at each block
  crossing; a path with an interior vertex of a block uses that block's tripled edge).
* **TOWER (i)** (`tower`): induction on `d` with `A = B = 𝒪_{d−1}`; closed forms
  `2·L_d = 9d² + 11d + 4`, `ρ_d ≤ 9d² + 2d + 2`.
* **TOWER (ii)** (`polylog`). NOT by the chain of R1.6 (Lemma SER and the greedy decomposition
  are not formalised): instead the same step with blocks of different sizes gives a system on
  EVERY `n` with `2 ≤ n ≤ 17·2^d − 7` (`gen`: split `n − 7` into two halves, tripled paths of
  `≤ 10` vertices at the bottom; bounds `c = 9d + 10`, `ρ ≤ 9d² + 18d + 10`). With
  `d = ⌊log₂ n⌋ − 2` for `n ≥ 19`, `2^{d+2} ≤ n`, so `n^q < 2^p` gives `(d + 2) q < p` and
  `ρ q² ≤ 18 (d + 2)² q² ≤ 18 p²`; for `n ≤ 18`, `ρ ≤ n ≤ 18` and `q < p`. This is a different
  (simpler) route to the same conclusion; Lemma SER itself is not checked here.

Nothing in R1.6 was found wrong. Axioms: the standard three only; no row of the ledger assumed.
-/
import RhoMinK.Rows.Q_RM_K_1.Stmt
import RhoMinK.Support.GPath
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace RhoMinK
namespace TW

open Equiv

/-! ## Fact G -/

/-- Neighbour table of G₁: `nbrT i x` lists the neighbours of `x` in colour `i`. -/
def nbrT (i : Fin 3) (x : Fin 11) : List (Fin 11) :=
  ([[[1], [0, 2], [1, 9], [4, 9], [3, 5], [4, 10], [7, 10], [6, 8], [7], [2, 3], [5, 6]],
    [[4], [3, 9], [6, 9], [1, 5], [0, 10], [3, 10], [2, 7], [6, 8], [7], [1, 2], [4, 5]],
    [[7], [3, 9], [7, 9], [1, 4], [3, 5], [4, 10], [8, 10], [0, 2], [6], [1, 2], [5, 6]]]
    : List (List (List (Fin 11)))).getD i.val [] |>.getD x.val []

theorem nbrT_spec : ∀ i x y, KAdj G1 i x y ↔ y ∈ nbrT i x := by decide

def isE (a b x y : Fin 11) : Bool := (x == a && y == b) || (x == b && y == a)

/-- DFS: `true` iff no PC continuation from `x` (previous colour `p`, visited `vis`) to `t`
ends with both flags set. -/
def chk (t : Fin 11) : ℕ → List (Fin 11) → Fin 11 → Option (Fin 3) → Bool → Bool → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, vis, x, p, ux, uy =>
    if x = t then !(ux && uy) else
    (List.finRange 3).all fun c => (p == some c) || (nbrT c x).all fun y =>
      vis.contains y || chk t f (x :: vis) y (some c) (ux || isE 2 9 x y) (uy || isE 5 10 x y)

set_option maxRecDepth 100000 in
theorem chk08 : chk 8 11 [] 0 none false false = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk80 : chk 0 11 [] 8 none false false = true := by decide +kernel

theorem uses_single {α : Type*} (x a b : α) : ¬ UsesEdge [x] a b := by
  rintro (h | h) <;> simpa using h.length_le

theorem infix2 {α : Type*} (a b x y : α) (l : List α) :
    [a, b] <:+: x :: y :: l ↔ (x = a ∧ y = b) ∨ [a, b] <:+: y :: l := by
  rw [List.infix_cons_iff]
  simp only [List.cons_prefix_cons, List.nil_prefix, and_true]
  constructor
  · rintro (⟨rfl, rfl⟩ | h)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr h
  · rintro (⟨rfl, rfl⟩ | h)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr h

theorem uses_cons (x y a b : Fin 11) (l : List (Fin 11)) :
    UsesEdge (x :: y :: l) a b ↔ isE a b x y = true ∨ UsesEdge (y :: l) a b := by
  unfold UsesEdge isE
  rw [infix2, infix2]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  tauto

theorem chk_sound (t : Fin 11) : ∀ (f : ℕ) (vis : List (Fin 11)) (x : Fin 11)
    (p : Option (Fin 3)) (ux uy : Bool), chk t f vis x p ux uy = true →
    ∀ l : List (Fin 11), (x :: l).Nodup → (∀ y ∈ x :: l, y ∉ vis) →
      GAlt (KAdj G1) p (x :: l) → (x :: l).getLast? = some t →
      ¬ ((ux = true ∨ UsesEdge (x :: l) 2 9) ∧ (uy = true ∨ UsesEdge (x :: l) 5 10))
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by simp [chk] at h
  | f + 1, vis, x, p, ux, uy, h, l, hnd, hvis, halt, hlast => by
    by_cases hx : x = t
    · subst hx
      have hl : l = [] := by
        rcases l with _ | ⟨y, l⟩
        · rfl
        · exfalso
          rw [getLast?_cons_ne (by simp)] at hlast
          exact (List.nodup_cons.1 hnd).1 (List.mem_of_getLast? hlast)
      subst hl
      rintro ⟨h1 | h1, h2 | h2⟩
      · simp [chk, h1, h2] at h
      · exact uses_single _ _ _ h2
      · exact uses_single _ _ _ h1
      · exact uses_single _ _ _ h1
    · rcases l with _ | ⟨y, l⟩
      · simp at hlast; exact absurd hlast hx
      obtain ⟨c, hpc, hadj, hrest⟩ := halt
      simp only [chk, if_neg hx, List.all_eq_true, List.mem_finRange, true_implies,
        Bool.or_eq_true, beq_iff_eq] at h
      rcases h c with h | h
      · exact absurd h hpc
      rcases h y ((nbrT_spec c x y).1 hadj) with h | h
      · exact absurd (List.contains_iff_mem.1 h) (hvis y (by simp))
      have IH := chk_sound t f (x :: vis) y (some c) _ _ h l hnd.of_cons (by
        intro z hz hz'
        rcases List.mem_cons.1 hz' with rfl | hz'
        · exact (List.nodup_cons.1 hnd).1 hz
        · exact hvis z (List.mem_cons_of_mem _ hz) hz') hrest (by
          rw [getLast?_cons_ne (by simp)] at hlast; exact hlast)
      rw [uses_cons, uses_cons]
      intro hh; apply IH
      simp only [Bool.or_eq_true]
      tauto

/-- **Fact G** (and its mirror image, from 8 to 0). -/
theorem factG_both (s t : Fin 11) (hst : (s = 0 ∧ t = 8) ∨ (s = 8 ∧ t = 0)) (l : List (Fin 11))
    (hl : GPC (KAdj G1) l) (hh : l.head? = some s) (ht : l.getLast? = some t) :
    ¬ (UsesEdge l 2 9 ∧ UsesEdge l 5 10) := by
  rcases l with _ | ⟨x, l⟩
  · simp at hh
  simp at hh; subst hh
  have hc : chk t 11 [] x none false false = true := by
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact chk08
    · exact chk80
  intro h
  exact chk_sound t 11 [] x none false false hc l hl.1 (by simp) hl.2 ht
    ⟨Or.inr h.1, Or.inr h.2⟩

theorem factG : FactG := by
  intro l hl
  exact factG_both 0 8 (Or.inl ⟨rfl, rfl⟩) l ⟨hl.1.1, (kalt_iff G1 none l).1 hl.1.2⟩ hl.2.1 hl.2.2

/-! ## The substituted system -/

/-- Vertices of `G₁` with the blocks substituted: the seven outside vertices of `G₁`, then the
block `A` (in place of `X = {2, 9}`) and the block `B` (in place of `Y = {5, 10}`). -/
abbrev SV (a b : ℕ) := Fin 7 ⊕ (Fin a ⊕ Fin b)

/-- The outside vertices `0, 1, 3, 4, 6, 7, 8` of `G₁`. -/
def oG : Fin 7 → Fin 11 := ![0, 1, 3, 4, 6, 7, 8]

/-- Positions of the outside vertices on the three paths (colour 0: `0,1,A,3,4,B,6,7,8`;
colour 1: `0,4,B←,3,1,A←,6,7,8`; colour 2: `0,7,A,1,3,4,B,6,8`). -/
def opos (a b : ℕ) (i : Fin 3) (o : Fin 7) : ℕ :=
  ([[0, 1, a + 2, a + 3, a + b + 4, a + b + 5, a + b + 6],
    [0, b + 3, b + 2, 1, a + b + 4, a + b + 5, a + b + 6],
    [0, a + 2, a + 3, a + 4, a + b + 5, 1, a + b + 6]].getD i.val []).getD o.val 0

variable {a b : ℕ} (HA : Fin 3 → Perm (Fin a)) (HB : Fin 3 → Perm (Fin b))

/-- Position of a vertex on path `i` of the substituted system. -/
def spos (i : Fin 3) : SV a b → ℕ
  | .inl o => opos a b i o
  | .inr (.inl x) => if i = 1 then b + 4 + (a - 1 - (HA i x).val) else 2 + (HA i x).val
  | .inr (.inr y) =>
    if i = 0 then a + 4 + (HB i y).val else if i = 1 then 2 + (b - 1 - (HB i y).val)
    else a + 5 + (HB i y).val

theorem fin3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

theorem spos_lt (i : Fin 3) (x : SV a b) : spos HA HB i x < a + b + 7 := by
  rcases x with o | x | y
  · rcases fin3 i with rfl | rfl | rfl <;> fin_cases o <;> simp [spos, opos] <;> omega
  · have := (HA i x).isLt; rcases fin3 i with rfl | rfl | rfl <;> simp [spos] <;> omega
  · have := (HB i y).isLt; rcases fin3 i with rfl | rfl | rfl <;> simp [spos] <;> omega

theorem spos_inj (ha : 1 ≤ a) (hb : 1 ≤ b) (i : Fin 3) {x y : SV a b}
    (h : spos HA HB i x = spos HA HB i y) : x = y := by
  rcases x with o | x | x <;> rcases y with o' | y | y
  · rcases fin3 i with rfl | rfl | rfl <;> fin_cases o <;> fin_cases o' <;>
      simp [spos, opos] at h ⊢ <;> omega
  · have := (HA i y).isLt
    rcases fin3 i with rfl | rfl | rfl <;> fin_cases o <;> simp [spos, opos] at h <;> omega
  · have := (HB i y).isLt
    rcases fin3 i with rfl | rfl | rfl <;> fin_cases o <;> simp [spos, opos] at h <;> omega
  · have := (HA i x).isLt
    rcases fin3 i with rfl | rfl | rfl <;> fin_cases o' <;> simp [spos, opos] at h <;> omega
  · have hx := (HA i x).isLt; have hy := (HA i y).isLt
    have e : (HA i x).val = (HA i y).val := by
      rcases fin3 i with rfl | rfl | rfl <;> simp [spos] at h <;> omega
    rw [(HA i).injective (Fin.ext e)]
  · have := (HA i x).isLt; have := (HB i y).isLt
    rcases fin3 i with rfl | rfl | rfl <;> simp [spos] at h <;> omega
  · have := (HB i x).isLt
    rcases fin3 i with rfl | rfl | rfl <;> fin_cases o' <;> simp [spos, opos] at h <;> omega
  · have := (HB i x).isLt; have := (HA i y).isLt
    rcases fin3 i with rfl | rfl | rfl <;> simp [spos] at h <;> omega
  · have hx := (HB i x).isLt; have hy := (HB i y).isLt
    have e : (HB i x).val = (HB i y).val := by
      rcases fin3 i with rfl | rfl | rfl <;> simp [spos] at h <;> omega
    rw [(HB i).injective (Fin.ext e)]

variable (uA vA : Fin a) (uB vB : Fin b)

/-- The host vertex of a vertex: outside vertices are themselves, the corners of `A` are `2`
(its `u`) and `9` (its `v`), those of `B` are `5` and `10`; interior vertices have none. -/
def emb : SV a b → Option (Fin 11)
  | .inl o => some (oG o)
  | .inr (.inl x) => if x = uA then some 2 else if x = vA then some 9 else none
  | .inr (.inr y) => if y = uB then some 5 else if y = vB then some 10 else none

variable {HA HB uA vA uB vB}
variable (hA : ∀ i, (HA i uA).val = 0 ∧ (HA i vA).val + 1 = a)
  (hB : ∀ i, (HB i uB).val = 0 ∧ (HB i vB).val + 1 = b) (ha : 2 ≤ a) (hb : 2 ≤ b)

include hA in
theorem eqA0 {i : Fin 3} {x : Fin a} (h : (HA i x).val = 0) : x = uA :=
  (HA i).injective (Fin.ext (h.trans (hA i).1.symm))

include hA in
theorem eqAa {i : Fin 3} {x : Fin a} (h : (HA i x).val + 1 = a) : x = vA :=
  (HA i).injective (Fin.ext (by have := (hA i).2; omega))

include hB in
theorem eqB0 {i : Fin 3} {x : Fin b} (h : (HB i x).val = 0) : x = uB :=
  (HB i).injective (Fin.ext (h.trans (hB i).1.symm))

include hB in
theorem eqBb {i : Fin 3} {x : Fin b} (h : (HB i x).val + 1 = b) : x = vB :=
  (HB i).injective (Fin.ext (by have := (hB i).2; omega))

include hA ha in
theorem uA_ne : uA ≠ vA := by
  intro e; have := hA 0; rw [e] at this; omega

include hB hb in
theorem uB_ne : uB ≠ vB := by
  intro e; have := hB 0; rw [e] at this; omega

include hA in
theorem embA0 {i : Fin 3} {x : Fin a} (h : (HA i x).val = 0) :
    emb uA vA uB vB (.inr (.inl x)) = some 2 := by
  rw [eqA0 hA h]; simp [emb]

include hA ha in
theorem embAa {i : Fin 3} {x : Fin a} (h : (HA i x).val + 1 = a) :
    emb uA vA uB vB (.inr (.inl x)) = some 9 := by
  rw [eqAa hA h]; simp [emb, (uA_ne hA ha).symm]

include hB in
theorem embB0 {i : Fin 3} {x : Fin b} (h : (HB i x).val = 0) :
    emb uA vA uB vB (.inr (.inr x)) = some 5 := by
  rw [eqB0 hB h]; simp [emb]

include hB hb in
theorem embBb {i : Fin 3} {x : Fin b} (h : (HB i x).val + 1 = b) :
    emb uA vA uB vB (.inr (.inr x)) = some 10 := by
  rw [eqBb hB h]; simp [emb, (uB_ne hB hb).symm]

include hA hB ha hb in
/-- An edge of the substituted system: inside `A`, inside `B`, or an edge of `G₁` between host
vertices with at least one outside vertex. -/
theorem step_cases {i : Fin 3} {x y : SV a b} (h : spos HA HB i x + 1 = spos HA HB i y) :
    (∃ x' y', x = .inr (.inl x') ∧ y = .inr (.inl y') ∧ KAdj HA i x' y') ∨
    (∃ x' y', x = .inr (.inr x') ∧ y = .inr (.inr y') ∧ KAdj HB i x' y') ∨
    (∃ p q, emb uA vA uB vB x = some p ∧ emb uA vA uB vB y = some q ∧ KAdj G1 i p q ∧
      (x.isLeft ∨ y.isLeft)) := by
  have e0 := fun x h => embA0 (uB := uB) (vB := vB) hA (i := i) (x := x) h
  have ea := fun x h => embAa (uB := uB) (vB := vB) hA ha (i := i) (x := x) h
  have f0 := fun x h => embB0 (uA := uA) (vA := vA) hB (i := i) (x := x) h
  have fb := fun x h => embBb (uA := uA) (vA := vA) hB hb (i := i) (x := x) h
  rcases x with o | x | x <;> rcases y with o' | y | y
  · rcases fin3 i with rfl | rfl | rfl <;> fin_cases o <;> fin_cases o' <;>
      simp [spos, opos] at h <;>
      first | (exfalso; omega) | (right; right; exact ⟨_, _, rfl, rfl, by decide, Or.inl rfl⟩)
  · have := (HA i y).isLt
    rcases fin3 i with rfl | rfl | rfl <;> fin_cases o <;> simp [spos, opos] at h
    all_goals
      first
      | (exfalso; omega)
      | (right; right; refine ⟨_, 2, rfl, e0 _ ?_, ?_, Or.inl rfl⟩ <;> first | decide | omega)
      | (right; right; refine ⟨_, 9, rfl, ea _ ?_, ?_, Or.inl rfl⟩ <;> first | decide | omega)
  · have := (HB i y).isLt
    rcases fin3 i with rfl | rfl | rfl <;> fin_cases o <;> simp [spos, opos] at h
    all_goals
      first
      | (exfalso; omega)
      | (right; right; refine ⟨_, 5, rfl, f0 _ ?_, ?_, Or.inl rfl⟩ <;> first | decide | omega)
      | (right; right; refine ⟨_, 10, rfl, fb _ ?_, ?_, Or.inl rfl⟩ <;> first | decide | omega)
  · have := (HA i x).isLt
    rcases fin3 i with rfl | rfl | rfl <;> fin_cases o' <;> simp [spos, opos] at h
    all_goals
      first
      | (exfalso; omega)
      | (right; right; refine ⟨2, _, e0 _ ?_, rfl, ?_, Or.inr rfl⟩ <;> first | decide | omega)
      | (right; right; refine ⟨9, _, ea _ ?_, rfl, ?_, Or.inr rfl⟩ <;> first | decide | omega)
  · have := (HA i x).isLt; have := (HA i y).isLt
    left; refine ⟨x, y, rfl, rfl, ?_⟩
    unfold KAdj
    rcases fin3 i with rfl | rfl | rfl <;> simp [spos] at h <;> omega
  · have := (HA i x).isLt; have := (HB i y).isLt
    rcases fin3 i with rfl | rfl | rfl <;> simp [spos] at h <;> omega
  · have := (HB i x).isLt
    rcases fin3 i with rfl | rfl | rfl <;> fin_cases o' <;> simp [spos, opos] at h
    all_goals
      first
      | (exfalso; omega)
      | (right; right; refine ⟨5, _, f0 _ ?_, rfl, ?_, Or.inr rfl⟩ <;> first | decide | omega)
      | (right; right; refine ⟨10, _, fb _ ?_, rfl, ?_, Or.inr rfl⟩ <;> first | decide | omega)
  · have := (HB i x).isLt; have := (HA i y).isLt
    rcases fin3 i with rfl | rfl | rfl <;> simp [spos] at h <;> omega
  · have := (HB i x).isLt; have := (HB i y).isLt
    right; left; refine ⟨x, y, rfl, rfl, ?_⟩
    unfold KAdj
    rcases fin3 i with rfl | rfl | rfl <;> simp [spos] at h <;> omega

variable (HA HB) in
/-- Adjacency of colour `i` in the substituted system. -/
def SAdj (i : Fin 3) (x y : SV a b) : Prop :=
  spos HA HB i x + 1 = spos HA HB i y ∨ spos HA HB i y + 1 = spos HA HB i x

theorem sadj_symm {i : Fin 3} {x y : SV a b} (h : SAdj HA HB i x y) : SAdj HA HB i y x := h.symm

theorem kadj_symm {k n : ℕ} {H : Fin k → Perm (Fin n)} {i : Fin k} {x y : Fin n}
    (h : KAdj H i x y) : KAdj H i y x := h.symm

include hA hB ha hb in
theorem sadj_cases {i : Fin 3} {x y : SV a b} (h : SAdj HA HB i x y) :
    (∃ x' y', x = .inr (.inl x') ∧ y = .inr (.inl y') ∧ KAdj HA i x' y') ∨
    (∃ x' y', x = .inr (.inr x') ∧ y = .inr (.inr y') ∧ KAdj HB i x' y') ∨
    (∃ p q, emb uA vA uB vB x = some p ∧ emb uA vA uB vB y = some q ∧ KAdj G1 i p q ∧
      (x.isLeft ∨ y.isLeft)) := by
  rcases h with h | h
  · exact step_cases hA hB ha hb h
  · rcases step_cases hA hB ha hb h with ⟨x', y', rfl, rfl, h'⟩ | ⟨x', y', rfl, rfl, h'⟩ |
      ⟨p, q, hp, hq, h', hl⟩
    · exact Or.inl ⟨y', x', rfl, rfl, kadj_symm h'⟩
    · exact Or.inr (Or.inl ⟨y', x', rfl, rfl, kadj_symm h'⟩)
    · exact Or.inr (Or.inr ⟨q, p, hq, hp, kadj_symm h', hl.symm⟩)

/-- Which part a vertex is in: `0` outside, `1` block `A`, `2` block `B`. -/
def blk : SV a b → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

theorem embA_some {x : Fin a} {p : Fin 11} (h : emb uA vA uB vB (.inr (.inl x)) = some p) :
    (x = uA ∧ p = 2) ∨ (x = vA ∧ p = 9) := by
  simp only [emb] at h
  split_ifs at h with h1 h2
  · cases h; exact Or.inl ⟨h1, rfl⟩
  · cases h; exact Or.inr ⟨h2, rfl⟩

theorem embB_some {x : Fin b} {p : Fin 11} (h : emb uA vA uB vB (.inr (.inr x)) = some p) :
    (x = uB ∧ p = 5) ∨ (x = vB ∧ p = 10) := by
  simp only [emb] at h
  split_ifs at h with h1 h2
  · cases h; exact Or.inl ⟨h1, rfl⟩
  · cases h; exact Or.inr ⟨h2, rfl⟩

theorem kadj_ne {k n : ℕ} {H : Fin k → Perm (Fin n)} {i : Fin k} {x y : Fin n}
    (h : KAdj H i x y) : x ≠ y := by
  rintro rfl; unfold KAdj at h; omega

theorem g1X : ∀ c : Fin 3, KAdj G1 c 2 9 ∧ KAdj G1 c 9 2 ∧ KAdj G1 c 5 10 ∧ KAdj G1 c 10 5 := by
  decide

/-- Two distinct corners of one block are joined in `G₁` by its tripled edge. -/
theorem corners_A {x y : Fin a} {p q : Fin 11} (hx : emb uA vA uB vB (.inr (.inl x)) = some p)
    (hy : emb uA vA uB vB (.inr (.inl y)) = some q) (hne : x ≠ y) (c : Fin 3) :
    KAdj G1 c p q ∧ ((p = 2 ∧ q = 9) ∨ (p = 9 ∧ q = 2)) := by
  rcases embA_some hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases embA_some hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd rfl hne
  · exact ⟨(g1X c).1, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨(g1X c).2.1, Or.inr ⟨rfl, rfl⟩⟩
  · exact absurd rfl hne

theorem corners_B {x y : Fin b} {p q : Fin 11} (hx : emb uA vA uB vB (.inr (.inr x)) = some p)
    (hy : emb uA vA uB vB (.inr (.inr y)) = some q) (hne : x ≠ y) (c : Fin 3) :
    KAdj G1 c p q ∧ ((p = 5 ∧ q = 10) ∨ (p = 10 ∧ q = 5)) := by
  rcases embB_some hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases embB_some hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd rfl hne
  · exact ⟨(g1X c).2.2.1, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨(g1X c).2.2.2, Or.inr ⟨rfl, rfl⟩⟩
  · exact absurd rfl hne

include hA hB ha hb in
theorem hedge (c : Fin 3) (x y : SV a b) (p q : Fin 11) (h : SAdj HA HB c x y)
    (hx : emb uA vA uB vB x = some p) (hy : emb uA vA uB vB y = some q) : KAdj G1 c p q := by
  rcases sadj_cases hA hB ha hb h with ⟨x', y', rfl, rfl, h'⟩ | ⟨x', y', rfl, rfl, h'⟩ |
    ⟨p', q', hp, hq, h', -⟩
  · exact (corners_A hx hy (kadj_ne h') c).1
  · exact (corners_B hx hy (kadj_ne h') c).1
  · rw [hx] at hp; rw [hy] at hq; cases hp; cases hq; exact h'

include hA hB ha hb in
theorem hint (c : Fin 3) (x y : SV a b) (h : SAdj HA HB c x y) (hx : emb uA vA uB vB x = none) :
    blk y = blk x := by
  rcases sadj_cases hA hB ha hb h with ⟨x', y', rfl, rfl, -⟩ | ⟨x', y', rfl, rfl, -⟩ |
    ⟨p', q', hp, -, -, -⟩
  · rfl
  · rfl
  · rw [hx] at hp; cases hp

theorem hcorner (x y : SV a b) (p q : Fin 11) (hx : emb uA vA uB vB x = some p)
    (hy : emb uA vA uB vB y = some q) (hne : x ≠ y) (hb' : blk x = blk y)
    (hm : ∃ m, emb uA vA uB vB m = none ∧ blk m = blk x) (c : Fin 3) : KAdj G1 c p q := by
  obtain ⟨m, hm1, hm2⟩ := hm
  rcases x with o | x | x <;> rcases y with o' | y | y <;> simp [blk] at hb'
  · rcases m with o'' | m | m <;> simp [blk] at hm2
    simp [emb] at hm1
  · exact (corners_A hx hy (fun e => hne (by rw [e])) c).1
  · exact (corners_B hx hy (fun e => hne (by rw [e])) c).1

include hA hB ha hb in
/-- Inside block `A` the adjacency is that of `HA`. -/
theorem sadj_A {c : Fin 3} {x y : Fin a} (h : SAdj HA HB c (.inr (.inl x)) (.inr (.inl y))) :
    KAdj HA c x y := by
  rcases sadj_cases hA hB ha hb h with ⟨x', y', h1, h2, h'⟩ | ⟨x', y', h1, h2, h'⟩ |
    ⟨p', q', -, -, -, hl⟩
  · cases h1; cases h2; exact h'
  · cases h1
  · simp at hl

include hA hB ha hb in
theorem sadj_B {c : Fin 3} {x y : Fin b} (h : SAdj HA HB c (.inr (.inr x)) (.inr (.inr y))) :
    KAdj HB c x y := by
  rcases sadj_cases hA hB ha hb h with ⟨x', y', h1, h2, h'⟩ | ⟨x', y', h1, h2, h'⟩ |
    ⟨p', q', -, -, -, hl⟩
  · cases h1
  · cases h1; cases h2; exact h'
  · simp at hl

/-! ### Parts of a path -/

def isO : SV a b → Bool
  | .inl _ => true
  | _ => false

def isA : SV a b → Bool
  | .inr (.inl _) => true
  | _ => false

def isB : SV a b → Bool
  | .inr (.inr _) => true
  | _ => false

def getO : SV a b → Option (Fin 7)
  | .inl o => some o
  | _ => none

theorem len_split (P : List (SV a b)) :
    P.length = P.countP isO + P.countP isA + P.countP isB := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rcases x with o | x | x <;> simp [List.countP_cons, isO, isA, isB, ih] <;> omega

theorem countO_le {P : List (SV a b)} (hP : P.Nodup) : P.countP isO ≤ 7 := by
  have h1 : ∀ P : List (SV a b), (P.filterMap getO).length = P.countP isO := by
    intro P
    induction P with
    | nil => rfl
    | cons x P ih =>
      rcases x with o | x | x <;> simp [List.filterMap_cons, List.countP_cons, getO, isO, ih]
  have h2 : (P.filterMap getO).Nodup := by
    refine hP.filterMap ?_
    intro x x' o hx hx'
    rcases x with o1 | x | x <;> rcases x' with o2 | x' | x' <;> simp [getO] at hx hx'
    rw [hx, hx']
  have := h2.length_le_card
  simp at this; rw [h1] at this; exact this

theorem count_two {P : List (SV a b)} (hP : P.Nodup) (pr : SV a b → Bool) (x1 x2 : SV a b)
    (h : ∀ x ∈ P, pr x = true → x = x1 ∨ x = x2) : P.countP pr ≤ 2 := by
  rw [List.countP_eq_length_filter]
  have hnd : (P.filter pr).Nodup := hP.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  calc (P.filter pr).toFinset.card ≤ ({x1, x2} : Finset (SV a b)).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [List.mem_toFinset, List.mem_filter] at hx
        rcases h x hx.1 hx.2 with rfl | rfl <;> simp
    _ ≤ 2 := Finset.card_le_two

include hA hB ha hb in
theorem hout_A (x y : SV a b) (h : ∃ c, SAdj HA HB c x y) (hx : isA x = true) (hy : isA y = false) :
    x = .inr (.inl uA) ∨ x = .inr (.inl vA) := by
  obtain ⟨c, h⟩ := h
  rcases sadj_cases hA hB ha hb h with ⟨x', y', rfl, rfl, -⟩ | ⟨x', y', rfl, rfl, -⟩ |
    ⟨p, q, hp, -, -, -⟩
  · simp [isA] at hy
  · simp [isA] at hx
  · rcases x with o | x | x <;> simp [isA] at hx
    rcases embA_some hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

include hA hB ha hb in
theorem hout_B (x y : SV a b) (h : ∃ c, SAdj HA HB c x y) (hx : isB x = true) (hy : isB y = false) :
    x = .inr (.inr uB) ∨ x = .inr (.inr vB) := by
  obtain ⟨c, h⟩ := h
  rcases sadj_cases hA hB ha hb h with ⟨x', y', rfl, rfl, -⟩ | ⟨x', y', rfl, rfl, -⟩ |
    ⟨p, q, hp, -, -, -⟩
  · simp [isB] at hx
  · simp [isB] at hy
  · rcases x with o | x | x <;> simp [isB] at hx
    rcases embB_some hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

/-! ### The three bounds of the substituted system -/

theorem combine (cA cB c L : ℕ) (hIA lIA hIB lIB : Prop) (e1 : ¬(hIA ∧ hIB)) (e2 : ¬(lIA ∧ lIB))
    (hc2 : 2 ≤ c) (hcL : c ≤ L)
    (oA : cA ≤ c ∨ (cA ≤ L + 1 ∧ (hIA ∨ lIA)) ∨ (cA ≤ 2 * L ∧ hIA ∧ lIA))
    (oB : cB ≤ c ∨ (cB ≤ L + 1 ∧ (hIB ∨ lIB)) ∨ (cB ≤ 2 * L ∧ hIB ∧ lIB)) :
    cA + cB ≤ 2 * L + c ∧ ((¬hIA ∧ ¬hIB) ∨ (¬lIA ∧ ¬lIB) → cA + cB ≤ L + c + 1) := by
  rcases oA with h | ⟨h, h'⟩ | ⟨h, h1, h2⟩ <;> rcases oB with g | ⟨g, g'⟩ | ⟨g, g1, g2⟩ <;>
    refine ⟨?_, fun hx => ?_⟩ <;> first | omega | (exfalso; tauto)

theorem notboth {o : Option (SV a b)} {p q : SV a b → Prop} (pr1 pr2 : SV a b → Bool)
    (hpr : ∀ x, pr1 x = true → pr2 x = true → False)
    (h1 : ∃ x ∈ o, pr1 x = true ∧ p x) (h2 : ∃ x ∈ o, pr2 x = true ∧ q x) : False := by
  obtain ⟨x, hx, hx1, -⟩ := h1
  obtain ⟨y, hy, hy1, -⟩ := h2
  rw [Option.mem_def] at hx hy
  rw [hx] at hy; cases hy
  exact hpr x hx1 hy1

theorem notboth1 {o : Option (SV a b)} {q : SV a b → Prop} (pr1 pr2 : SV a b → Bool)
    (hpr : ∀ x, pr1 x = true → pr2 x = true → False)
    (h1 : ∃ x ∈ o, pr1 x = true) (h2 : ∃ x ∈ o, pr2 x = true ∧ q x) : False := by
  obtain ⟨x, hx, hx1⟩ := h1
  exact notboth (p := fun _ => True) pr1 pr2 hpr ⟨x, hx, hx1, trivial⟩ h2

theorem exAB (x : SV a b) (h1 : isA x = true) (h2 : isB x = true) : False := by
  rcases x with o | x | x <;> simp [isA, isB] at h1 h2
theorem exOA (x : SV a b) (h1 : isO x = true) (h2 : isA x = true) : False := by
  rcases x with o | x | x <;> simp [isA, isO] at h1 h2
theorem exOB (x : SV a b) (h1 : isO x = true) (h2 : isB x = true) : False := by
  rcases x with o | x | x <;> simp [isB, isO] at h1 h2

theorem not_all {P : List (SV a b)} (pr1 pr2 : SV a b → Bool)
    (hpr : ∀ x, pr1 x = true → pr2 x = true → False) (o : Option (SV a b))
    (ho : o = P.head? ∨ o = P.getLast?) (h1 : ∃ x ∈ o, pr1 x = true) :
    ¬ ∀ x ∈ P, pr2 x = true := by
  intro h
  obtain ⟨x, hx, hx1⟩ := h1
  have : x ∈ P := by
    rcases ho with rfl | rfl
    · exact List.mem_of_mem_head? hx
    · exact List.mem_of_getLast? hx
  exact hpr x hx1 (h x this)

theorem len_le_one {α : Type*} {P : List α} (hP : P.Nodup) {x : α} (h1 : P.head? = some x)
    (h2 : P.getLast? = some x) : P.length ≤ 1 := by
  rcases P with _ | ⟨y, P⟩
  · simp
  · rcases P with _ | ⟨z, P⟩
    · simp
    · exfalso
      simp at h1; subst h1
      rw [getLast?_cons_ne (by simp)] at h2
      exact (List.nodup_cons.1 hP).1 (List.mem_of_getLast? h2)

theorem fm_head {α β : Type*} (f : α → Option β) {P : List α} {x : α} {p : β}
    (h : P.head? = some x) (hx : f x = some p) : (P.filterMap f).head? = some p := by
  rcases P with _ | ⟨y, P⟩
  · simp at h
  · simp at h; subst h; simp [hx]

theorem fm_last {α β : Type*} (f : α → Option β) {P : List α} {x : α} {p : β}
    (h : P.getLast? = some x) (hx : f x = some p) : (P.filterMap f).getLast? = some p := by
  have hP : P = P.dropLast ++ [x] := by
    rw [List.getLast?_eq_some_iff] at h
    obtain ⟨ys, rfl⟩ := h
    simp
  rw [hP, List.filterMap_append]
  simp [hx]

theorem oG_inj : ∀ o o' : Fin 7, oG o = oG o' → o = o' := by decide
theorem oG_ne : ∀ o : Fin 7, oG o ≠ 2 ∧ oG o ≠ 9 ∧ oG o ≠ 5 ∧ oG o ≠ 10 := by decide

theorem emb_inj (x y : SV a b) (p : Fin 11) (hx : emb uA vA uB vB x = some p)
    (hy : emb uA vA uB vB y = some p) : x = y := by
  rcases x with o | x | x <;> rcases y with o' | y | y
  · simp [emb] at hx hy; rw [oG_inj o o' (hx.trans hy.symm)]
  · simp [emb] at hx; have := oG_ne o
    rcases embA_some hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp_all
  · simp [emb] at hx; have := oG_ne o
    rcases embB_some hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp_all
  · simp [emb] at hy; have := oG_ne o'
    rcases embA_some hx with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp_all
  · rcases embA_some hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases embA_some hy with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp_all
  · rcases embA_some hx with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      rcases embB_some hy with ⟨-, h⟩ | ⟨-, h⟩ <;> simp_all
  · simp [emb] at hy; have := oG_ne o'
    rcases embB_some hx with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp_all
  · rcases embB_some hx with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      rcases embA_some hy with ⟨-, h⟩ | ⟨-, h⟩ <;> simp_all
  · rcases embB_some hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases embB_some hy with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp_all

variable {c L ρ : ℕ}

include hA hB ha hb in
theorem out_A (bA : Bnd HA uA vA c L ρ) (hc2 : 2 ≤ c) {P : List (SV a b)}
    (hP : GPC (SAdj HA HB) P) :
    ((∀ x ∈ P, isA x = true) → P.length ≤ ρ) ∧
      BOut isA (.inr (.inl uA) : SV a b) (.inr (.inl vA)) c L P :=
  block_out bA (SAdj HA HB) (fun x => .inr (.inl x)) (fun x y h => by simpa using h)
    (fun _ _ _ h => sadj_A hA hB ha hb h) isA
    (fun x hx => by rcases x with o | x | x <;> simp [isA] at hx; exact ⟨x, rfl⟩) (fun _ => rfl)
    (hout_A hA hB ha hb) (fun _ _ _ h => sadj_symm h) (uA_ne hA ha) hc2 hP

include hA hB ha hb in
theorem out_B (bB : Bnd HB uB vB c L ρ) (hc2 : 2 ≤ c) {P : List (SV a b)}
    (hP : GPC (SAdj HA HB) P) :
    ((∀ x ∈ P, isB x = true) → P.length ≤ ρ) ∧
      BOut isB (.inr (.inr uB) : SV a b) (.inr (.inr vB)) c L P :=
  block_out bB (SAdj HA HB) (fun x => .inr (.inr x)) (fun x y h => by simpa using h)
    (fun _ _ _ h => sadj_B hA hB ha hb h) isB
    (fun x hx => by rcases x with o | x | x <;> simp [isB] at hx; exact ⟨x, rfl⟩) (fun _ => rfl)
    (hout_B hA hB ha hb) (fun _ _ _ h => sadj_symm h) (uB_ne hB hb) hc2 hP

include hA hB ha hb in
/-- An interior vertex of a block on a PC path from `0` to `8` (or back) makes its projection
use the block's tripled edge. -/
theorem proj_uses {P : List (SV a b)} (hP : GPC (SAdj HA HB) P)
    (hh : ∀ x ∈ P.head?, emb uA vA uB vB x ≠ none) (hl : ∀ x ∈ P.getLast?, emb uA vA uB vB x ≠ none) :
    GPC (KAdj G1) (P.filterMap (emb uA vA uB vB)) ∧
    ((∃ m ∈ P, isA m = true ∧ emb uA vA uB vB m = none) →
      UsesEdge (P.filterMap (emb uA vA uB vB)) 2 9) ∧
    ((∃ m ∈ P, isB m = true ∧ emb uA vA uB vB m = none) →
      UsesEdge (P.filterMap (emb uA vA uB vB)) 5 10) := by
  have h3' : ∀ a b : Fin 3, ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by decide
  have h3 : ∀ a b : Option (Fin 3), ∃ c : Fin 3, a ≠ some c ∧ b ≠ some c := by
    intro a b
    obtain ⟨c, h1, h2⟩ := h3' (a.getD 0) (b.getD 0)
    exact ⟨c, by rintro rfl; exact h1 rfl, by rintro rfl; exact h2 rfl⟩
  have H := galt_proj (SAdj HA HB) (KAdj G1) (emb uA vA uB vB) blk h3
    (fun _ _ _ h => sadj_symm h) (hedge hA hB ha hb) (hint hA hB ha hb) hcorner
    P.length P none le_rfl hP.1 hP.2 hh hl
  refine ⟨⟨hP.1.filterMap (fun x y p hx hy => emb_inj x y p hx hy), H.1⟩, ?_, ?_⟩
  · rintro ⟨m, hm, hmA, hmn⟩
    obtain ⟨x, -, z, -, hne, hbx, hbz, p, q, hp, hq, hinf⟩ := H.2 m hm hmn
    rcases m with o | m | m <;> simp [isA] at hmA
    rcases x with o | x | x <;> simp [blk] at hbx
    rcases z with o | z | z <;> simp [blk] at hbz
    rcases (corners_A hp hq (fun e => hne (by rw [e])) 0).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hinf
    · exact Or.inr hinf
  · rintro ⟨m, hm, hmB, hmn⟩
    obtain ⟨x, -, z, -, hne, hbx, hbz, p, q, hp, hq, hinf⟩ := H.2 m hm hmn
    rcases m with o | m | m <;> simp [isB] at hmB
    rcases x with o | x | x <;> simp [blk] at hbx
    rcases z with o | z | z <;> simp [blk] at hbz
    rcases (corners_B hp hq (fun e => hne (by rw [e])) 0).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hinf
    · exact Or.inr hinf

theorem corner_of_A {P : List (SV a b)} (h : ¬ ∃ m ∈ P, isA m = true ∧ emb uA vA uB vB m = none) :
    ∀ x ∈ P, isA x = true → x = .inr (.inl uA) ∨ x = .inr (.inl vA) := by
  intro x hx hxA
  rcases x with o | x | x <;> simp [isA] at hxA
  cases he : emb uA vA uB vB (.inr (.inl x)) with
  | none => exact absurd ⟨_, hx, rfl, he⟩ h
  | some p => rcases embA_some he with ⟨rfl, -⟩ | ⟨rfl, -⟩
              · exact Or.inl rfl
              · exact Or.inr rfl

theorem corner_of_B {P : List (SV a b)} (h : ¬ ∃ m ∈ P, isB m = true ∧ emb uA vA uB vB m = none) :
    ∀ x ∈ P, isB x = true → x = .inr (.inr uB) ∨ x = .inr (.inr vB) := by
  intro x hx hxB
  rcases x with o | x | x <;> simp [isB] at hxB
  cases he : emb uA vA uB vB (.inr (.inr x)) with
  | none => exact absurd ⟨_, hx, rfl, he⟩ h
  | some p => rcases embB_some he with ⟨rfl, -⟩ | ⟨rfl, -⟩
              · exact Or.inl rfl
              · exact Or.inr rfl

include hA hB ha hb in
/-- The crossing bound: a PC path between the two outside ends `0` and `8` crosses at most one
block (Fact G through the projection), so it has at most `c + 9` vertices. -/
theorem cross_bound (bA : Bnd HA uA vA c L ρ) (bB : Bnd HB uB vB c L ρ) (hc2 : 2 ≤ c)
    {P : List (SV a b)} (hP : GPC (SAdj HA HB) P) (o1 o2 : Fin 7)
    (hst : (oG o1 = 0 ∧ oG o2 = 8) ∨ (oG o1 = 8 ∧ oG o2 = 0))
    (hh : P.head? = some (.inl o1)) (hl : P.getLast? = some (.inl o2)) : P.length ≤ c + 9 := by
  obtain ⟨-, oA⟩ := out_A hA hB ha hb bA hc2 hP
  obtain ⟨-, oB⟩ := out_B hA hB ha hb bB hc2 hP
  have hlen := len_split P
  have hO := countO_le hP.1
  have hpr := proj_uses hA hB ha hb hP (by rw [hh]; simp [emb]) (by rw [hl]; simp [emb])
  have hG := factG_both (oG o1) (oG o2) hst _ hpr.1 (fm_head _ hh rfl) (fm_last _ hl rfl)
  have hOh : ∃ x ∈ P.head?, isO x = true := ⟨_, hh, rfl⟩
  have hOl : ∃ x ∈ P.getLast?, isO x = true := ⟨_, hl, rfl⟩
  have cA : P.countP isA ≤ c := by
    rcases oA with h | h | ⟨-, h | h⟩ | ⟨-, h, -⟩
    · exact absurd h (not_all isO isA exOA _ (Or.inl rfl) hOh)
    · exact h
    · exact (notboth1 isO isA exOA hOh h).elim
    · exact (notboth1 isO isA exOA hOl h).elim
    · exact (notboth1 isO isA exOA hOh h).elim
  have cB : P.countP isB ≤ c := by
    rcases oB with h | h | ⟨-, h | h⟩ | ⟨-, h, -⟩
    · exact absurd h (not_all isO isB exOB _ (Or.inl rfl) hOh)
    · exact h
    · exact (notboth1 isO isB exOB hOh h).elim
    · exact (notboth1 isO isB exOB hOl h).elim
    · exact (notboth1 isO isB exOB hOh h).elim
  by_cases iA : ∃ m ∈ P, isA m = true ∧ emb uA vA uB vB m = none
  · have iB : ¬ ∃ m ∈ P, isB m = true ∧ emb uA vA uB vB m = none :=
      fun iB => hG ⟨hpr.2.1 iA, hpr.2.2 iB⟩
    have := count_two hP.1 isB _ _ (corner_of_B iB)
    omega
  · have := count_two hP.1 isA _ _ (corner_of_A iA)
    omega

include hA hB ha hb in
/-- The three bounds of `G₁` with blocks `A`, `B` substituted (recurrences of RM-K R1.6). -/
theorem sv_bounds (bA : Bnd HA uA vA c L ρ) (bB : Bnd HB uB vB c L ρ) (hc2 : 2 ≤ c)
    (hcL : c ≤ L) {P : List (SV a b)} (hP : GPC (SAdj HA HB) P) :
    P.length ≤ max ρ (2 * L + c + 7) ∧
    (((∃ x ∈ P.head?, isO x = true) ∨ (∃ x ∈ P.getLast?, isO x = true)) →
      P.length ≤ L + c + 8) ∧
    ((P.head? = some (.inl 0) ∨ P.head? = some (.inl 6)) →
      (P.getLast? = some (.inl 0) ∨ P.getLast? = some (.inl 6)) → P.length ≤ c + 9) := by
  obtain ⟨ρA, oA⟩ := out_A hA hB ha hb bA hc2 hP
  obtain ⟨ρB, oB⟩ := out_B hA hB ha hb bB hc2 hP
  have hlen := len_split P
  have hO := countO_le hP.1
  refine ⟨?_, ?_, ?_⟩
  · rcases oA with allA | oA'
    · exact le_max_of_le_left (ρA allA)
    rcases oB with allB | oB'
    · exact le_max_of_le_left (ρB allB)
    have := (combine _ _ c L _ _ _ _ (by rintro ⟨h1, h2⟩; exact notboth isA isB exAB h1 h2)
      (by rintro ⟨h1, h2⟩; exact notboth isA isB exAB h1 h2) hc2 hcL oA' oB').1
    exact le_max_of_le_right (by omega)
  · intro hend
    rcases oA with allA | oA'
    · rcases hend with h | h
      · exact absurd allA (not_all isO isA exOA _ (Or.inl rfl) h)
      · exact absurd allA (not_all isO isA exOA _ (Or.inr rfl) h)
    rcases oB with allB | oB'
    · rcases hend with h | h
      · exact absurd allB (not_all isO isB exOB _ (Or.inl rfl) h)
      · exact absurd allB (not_all isO isB exOB _ (Or.inr rfl) h)
    have := (combine _ _ c L _ _ _ _ (by rintro ⟨h1, h2⟩; exact notboth isA isB exAB h1 h2)
      (by rintro ⟨h1, h2⟩; exact notboth isA isB exAB h1 h2) hc2 hcL oA' oB').2 (by
        rcases hend with h | h
        · exact Or.inl ⟨fun h' => notboth1 isO isA exOA h h', fun h' => notboth1 isO isB exOB h h'⟩
        · exact Or.inr ⟨fun h' => notboth1 isO isA exOA h h', fun h' => notboth1 isO isB exOB h h'⟩)
    omega
  · intro hh hl
    by_cases len1 : P.length ≤ 1
    · omega
    rcases hh with hh | hh <;> rcases hl with hl | hl
    · exact absurd (len_le_one hP.1 hh hl) len1
    · exact cross_bound hA hB ha hb bA bB hc2 hP 0 6 (Or.inl ⟨rfl, rfl⟩) hh hl
    · exact cross_bound hA hB ha hb bA bB hc2 hP 6 0 (Or.inr ⟨rfl, rfl⟩) hh hl
    · exact absurd (len_le_one hP.1 hh hl) len1

/-! ### Relabelling to `Fin (a + b + 7)` -/

variable (HA HB) in
/-- Path `i` of the substituted system as a bijection onto positions. -/
noncomputable def posE (ha : 1 ≤ a) (hb : 1 ≤ b) (i : Fin 3) : SV a b ≃ Fin (a + b + 7) :=
  Equiv.ofBijective (fun x => ⟨spos HA HB i x, spos_lt HA HB i x⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y h => spos_inj HA HB ha hb i (by simpa using h), by simp; omega⟩)

variable (HA HB) in
/-- The substituted system on `Fin (a + b + 7)` (vertices labelled by their position on path 0). -/
noncomputable def Hs (ha : 1 ≤ a) (hb : 1 ≤ b) : Fin 3 → Perm (Fin (a + b + 7)) :=
  fun i => (posE HA HB ha hb 0).symm.trans (posE HA HB ha hb i)

theorem kadj_Hs (ha : 1 ≤ a) (hb : 1 ≤ b) (i : Fin 3) (x y : Fin (a + b + 7))
    (h : KAdj (Hs HA HB ha hb) i x y) :
    SAdj HA HB i ((posE HA HB ha hb 0).symm x) ((posE HA HB ha hb 0).symm y) := by
  unfold KAdj at h; unfold SAdj
  simpa [Hs, posE] using h

/-- A system of three Hamiltonian paths on `Fin n` with common ends and bounds `c`, `L`, `ρ`. -/
def Good (n c L ρ : ℕ) : Prop :=
  ∃ (H : Fin 3 → Perm (Fin n)) (u v : Fin n),
    (∀ i, (H i u).val = 0 ∧ (H i v).val + 1 = n) ∧ Bnd H u v c L ρ

theorem good_mono {n c L ρ c' L' ρ' : ℕ} (h : Good n c L ρ) (hc : c ≤ c') (hL : L ≤ L')
    (hρ : ρ ≤ ρ') : Good n c' L' ρ' := by
  obtain ⟨H, u, v, he, h1, h2, h3⟩ := h
  exact ⟨H, u, v, he, fun l hl => (h1 l hl).trans hρ, fun l hl h => (h2 l hl h).trans hL,
    fun l hl h h' => (h3 l hl h h').trans hc⟩

/-- A tripled path on `m ≥ 2` vertices: `c = L = ρ = m`. -/
theorem good_base {m : ℕ} (hm : 2 ≤ m) : Good m m m m := by
  have hlen : ∀ l : List (Fin m), IsKPC (fun _ => 1 : Fin 3 → Perm (Fin m)) l → l.length ≤ m :=
    fun l hl => by simpa using hl.1.length_le_card
  refine ⟨fun _ => 1, ⟨0, by omega⟩, ⟨m - 1, by omega⟩, fun i => ⟨rfl, by simp; omega⟩,
    hlen, fun l hl _ => hlen l hl, fun l hl _ _ => hlen l hl⟩

/-- **The substitution step**: `G₁` with `X`, `Y` replaced by systems with bounds `c ≤ L`, `ρ`
has bounds `c + 9`, `L + c + 8`, `max ρ (2L + c + 7)`. -/
theorem good_step {a b c L ρ : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (gA : Good a c L ρ)
    (gB : Good b c L ρ) (hc2 : 2 ≤ c) (hcL : c ≤ L) :
    Good (a + b + 7) (c + 9) (L + c + 8) (max ρ (2 * L + c + 7)) := by
  obtain ⟨HA, uA, vA, hA, bA⟩ := gA
  obtain ⟨HB, uB, vB, hB, bB⟩ := gB
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  set e := (posE HA HB ha1 hb1 0).symm with he
  have key : ∀ l : List (Fin (a + b + 7)), IsKPC (Hs HA HB ha1 hb1) l →
      GPC (SAdj HA HB) (l.map e) := fun l hl => by
    rw [iskpc_iff] at hl
    exact ⟨hl.1.map e.injective, galt_map e (fun c x y h => kadj_Hs ha1 hb1 c x y h) none l hl.2⟩
  have hu : e (posE HA HB ha1 hb1 0 (.inl 0)) = .inl 0 := by simp [he]
  have hv : e (posE HA HB ha1 hb1 0 (.inl 6)) = .inl 6 := by simp [he]
  refine ⟨Hs HA HB ha1 hb1, posE HA HB ha1 hb1 0 (.inl 0), posE HA HB ha1 hb1 0 (.inl 6), ?_,
    ?_, ?_, ?_⟩
  · intro i
    have hpos : ∀ x, (Hs HA HB ha1 hb1 i (posE HA HB ha1 hb1 0 x)).val = spos HA HB i x := by
      intro x; simp only [Hs, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
    rw [hpos, hpos]
    rcases fin3 i with rfl | rfl | rfl <;> simp [spos, opos]
  · intro l hl
    have := (sv_bounds hA hB ha hb bA bB hc2 hcL (key l hl)).1
    simpa using this
  · intro l hl hend
    have := (sv_bounds hA hB ha hb bA bB hc2 hcL (key l hl)).2.1 (by
      rw [List.head?_map, List.getLast?_map]
      rcases hend with h | h | h | h <;> rw [h]
      · exact Or.inl ⟨_, rfl, by rw [hu]; rfl⟩
      · exact Or.inl ⟨_, rfl, by rw [hv]; rfl⟩
      · exact Or.inr ⟨_, rfl, by rw [hu]; rfl⟩
      · exact Or.inr ⟨_, rfl, by rw [hv]; rfl⟩)
    simp at this; omega
  · intro l hl h1 h2
    have := (sv_bounds hA hB ha hb bA bB hc2 hcL (key l hl)).2.2 (by
      rw [List.head?_map]
      rcases h1 with h | h <;> rw [h]
      · exact Or.inl (by simp [hu])
      · exact Or.inr (by simp [hv])) (by
      rw [List.getLast?_map]
      rcases h2 with h | h <;> rw [h]
      · exact Or.inl (by simp [hu])
      · exact Or.inr (by simp [hv]))
    simpa using this

/-! ### The tower `𝒪_d` and the balanced towers on every `n` -/

/-- `L` and `ρ` bounds of the tower `𝒪_d` (recurrences of R1.6, `c_d = 9d + 2`). -/
def Lt : ℕ → ℕ
  | 0 => 2
  | d + 1 => Lt d + (9 * d + 2) + 8

def Rt : ℕ → ℕ
  | 0 => 2
  | d + 1 => max (Rt d) (2 * Lt d + (9 * d + 2) + 7)

theorem Lt_ge (d : ℕ) : 9 * d + 2 ≤ Lt d := by
  induction d with
  | zero => simp [Lt]
  | succ d ih => simp only [Lt]; omega

theorem Lt_eq (d : ℕ) : 2 * Lt d = 9 * d ^ 2 + 11 * d + 4 := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [Lt]; ring_nf; ring_nf at ih; linarith

theorem Rt_le (d : ℕ) : Rt d ≤ 9 * d ^ 2 + 2 * d + 2 := by
  induction d with
  | zero => simp [Rt]
  | succ d ih =>
    simp only [Rt]
    have := Lt_eq d
    refine max_le ?_ ?_ <;> nlinarith

/-- **Theorem TOWER (i)**: the tower `𝒪_d` on `9·2^d − 7` vertices. -/
theorem tower (d : ℕ) : Good (9 * 2 ^ d - 7) (9 * d + 2) (Lt d) (Rt d) := by
  induction d with
  | zero => exact good_base (m := 2) le_rfl
  | succ d ih =>
    have h1 := Nat.one_le_two_pow (n := d)
    have hN : 9 * 2 ^ (d + 1) - 7 = (9 * 2 ^ d - 7) + (9 * 2 ^ d - 7) + 7 := by
      rw [pow_succ]; omega
    rw [hN]
    have h2 : 2 ≤ 9 * 2 ^ d - 7 := by omega
    exact good_mono (good_step h2 h2 ih ih (by omega) (Lt_ge d)) (by omega) le_rfl le_rfl

/-- Bounds of the balanced towers (tripled paths of at most 10 vertices at the bottom). -/
def Lg : ℕ → ℕ
  | 0 => 10
  | d + 1 => Lg d + (9 * d + 10) + 8

def Rg : ℕ → ℕ
  | 0 => 10
  | d + 1 => max (Rg d) (2 * Lg d + (9 * d + 10) + 7)

theorem Lg_ge (d : ℕ) : 9 * d + 10 ≤ Lg d := by
  induction d with
  | zero => simp [Lg]
  | succ d ih => simp only [Lg]; omega

theorem Rg_ge (d : ℕ) : 10 ≤ Rg d := by
  induction d with
  | zero => simp [Rg]
  | succ d ih => simp only [Rg]; omega

theorem Lg_eq (d : ℕ) : 2 * Lg d = 9 * d ^ 2 + 27 * d + 20 := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [Lg]; ring_nf; ring_nf at ih; linarith

theorem Rg_le (d : ℕ) : Rg d ≤ 9 * d ^ 2 + 18 * d + 10 := by
  induction d with
  | zero => simp [Rg]
  | succ d ih =>
    simp only [Rg]
    have := Lg_eq d
    refine max_le ?_ ?_ <;> nlinarith

/-- Every `n` with `2 ≤ n ≤ 17·2^d − 7` carries a system of depth `d`: split `n − 7` into two
halves and recurse (tripled paths for `n ≤ 10`). -/
theorem gen (d : ℕ) : ∀ n, 2 ≤ n → n ≤ 17 * 2 ^ d - 7 → Good n (9 * d + 10) (Lg d) (Rg d) := by
  induction d with
  | zero =>
    intro n h2 hn
    exact good_mono (good_base h2) (by omega) (by simp [Lg]; omega) (by simp [Rg]; omega)
  | succ d ih =>
    intro n h2 hn
    have hLg := Lg_ge (d + 1)
    have hRg := Rg_ge (d + 1)
    by_cases h10 : n ≤ 10
    · exact good_mono (good_base h2) (by omega) (by omega) (by omega)
    have h1 := Nat.one_le_two_pow (n := d)
    rw [pow_succ] at hn
    have ha : 2 ≤ (n - 7) / 2 := by omega
    have hb : 2 ≤ n - 7 - (n - 7) / 2 := by omega
    have := good_step ha hb (ih _ ha (by omega)) (ih _ hb (by omega)) (by omega) (Lg_ge d)
    have hn' : (n - 7) / 2 + (n - 7 - (n - 7) / 2) + 7 = n := by omega
    rw [hn'] at this
    exact good_mono this (by omega) le_rfl le_rfl

theorem rhoK_le {n ρ : ℕ} {H : Fin 3 → Perm (Fin n)} (h : ∀ l, IsKPC H l → l.length ≤ ρ) :
    rhoK H ≤ ρ := by
  by_cases h0 : rhoK H = 0
  · rw [h0]; exact Nat.zero_le _
  · obtain ⟨f, hf⟩ := Nat.findGreatest_of_ne_zero rfl h0
    have := h _ hf
    rwa [List.length_ofFn] at this

theorem rhoMinK_le {n : ℕ} (H : Fin 3 → Perm (Fin n)) : rhoMinK 3 n ≤ rhoK H :=
  Finset.inf'_le _ (Finset.mem_univ _)

/-- **Theorem TOWER (ii)** in the log-free form of the statement. -/
theorem polylog (n : ℕ) (hn : 2 ≤ n) (p q : ℕ) (hpq : n ^ q < 2 ^ p) :
    rhoMinK 3 n * q ^ 2 ≤ 18 * p ^ 2 := by
  have hqp : q < p := by
    have : 2 ^ q < 2 ^ p := lt_of_le_of_lt (Nat.pow_le_pow_left hn q) hpq
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  by_cases h18 : n ≤ 18
  · have h1 : rhoMinK 3 n ≤ 18 :=
      (rhoMinK_le (fun _ => 1)).trans ((Nat.findGreatest_le n).trans h18)
    calc rhoMinK 3 n * q ^ 2 ≤ 18 * q ^ 2 := Nat.mul_le_mul_right _ h1
      _ ≤ 18 * p ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqp.le 2)
  · have hlog := Nat.pow_log_le_self 2 (x := n) (by omega)
    have hlt := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
    have h4 : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
    obtain ⟨d, hd⟩ : ∃ d, Nat.log 2 n = d + 2 := ⟨Nat.log 2 n - 2, by omega⟩
    rw [hd] at hlog hlt
    have h1 := Nat.one_le_two_pow (n := d)
    have hlt' : n < 8 * 2 ^ d := by
      have : 2 ^ (d + 2).succ = 8 * 2 ^ d := by rw [Nat.succ_eq_add_one, pow_add, pow_add]; ring
      omega
    obtain ⟨H, u, v, -, hb, -, -⟩ := gen d n hn (by omega)
    have hρ : rhoMinK 3 n ≤ 9 * d ^ 2 + 18 * d + 10 :=
      (rhoMinK_le H).trans ((rhoK_le hb).trans (Rg_le d))
    have hdq : (d + 2) * q < p := by
      have : 2 ^ ((d + 2) * q) < 2 ^ p := by
        rw [pow_mul]; exact lt_of_le_of_lt (Nat.pow_le_pow_left hlog q) hpq
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
    have e2 : ((d + 2) * q) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hdq.le 2
    calc rhoMinK 3 n * q ^ 2 ≤ (9 * d ^ 2 + 18 * d + 10) * q ^ 2 := Nat.mul_le_mul_right _ hρ
      _ ≤ 18 * ((d + 2) * q) ^ 2 := by ring_nf; nlinarith [Nat.zero_le (d * q ^ 2), Nat.zero_le q]
      _ ≤ 18 * p ^ 2 := Nat.mul_le_mul_left _ e2

end TW

open TW in
/-- **Q-RM-K.1 (Theorem TOWER).** -/
theorem q_rm_k_1 : Stmt_Q_RM_K_1 := by
  refine ⟨factG, fun d => ?_, polylog⟩
  obtain ⟨H, u, v, he, h1, -, h3⟩ := tower d
  exact ⟨H, u, v, he, fun l hl => h3 l hl.1 (Or.inl hl.2.1) (Or.inr hl.2.2),
    (rhoK_le h1).trans (Rt_le d)⟩

namespace TW
end TW
end RhoMinK
