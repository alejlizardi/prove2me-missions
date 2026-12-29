import Definitions.Def_Cycbp_Basic
import Definitions.Def_Cycbp_PathFn
import Definitions.Def_EveryCaterpillar_Caterpillar
import Definitions.Def_EveryCaterpillar_Conj1
import Definitions.Def_EveryCaterpillar_S12
import Definitions.Def_FMS1_HProcess
import Definitions.Def_FMS1_MaxRunningTime
import Definitions.Def_FMS1_RunningTime
import Theorems.Thm_EveryCaterpillar_lem_s12
import Theorems.Thm_EveryCaterpillar_lem_star
import Theorems.Thm_FMS1_StepBridge_copyCount_lt_iff
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Set.Card
import Mathlib.Order.Bounds.Basic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Order.Lattice.Nat
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Flatten
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.List.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.List
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Basic

section

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- Reversal. -/
theorem IsPathFn.reverse {k : ℕ} {f : ℕ → V} {x y : V} (h : IsPathFn G k f x y) :
    IsPathFn G k (fun i => f (k - 1 - i)) y x where
  pos := h.pos
  start := by simpa using h.stop
  stop := by simpa [Nat.sub_self] using h.start
  adj i hi := by
    have := h.adj (k - 1 - (i + 1)) (by omega)
    rw [show k - 1 - (i + 1) + 1 = k - 1 - i by omega] at this
    exact this.symm
  inj i j hi hj e := by
    have := h.inj _ _ (by omega) (by omega) e
    omega

/-- Monotonicity: a path in `G` is a path in any `H ≥ G`. -/
theorem IsPathFn.mono {H : SimpleGraph V} (hGH : G ≤ H) {k : ℕ} {f : ℕ → V} {x y : V}
    (h : IsPathFn G k f x y) : IsPathFn H k f x y :=
  ⟨h.pos, h.start, h.stop, fun i hi => hGH (h.adj i hi), h.inj⟩

end Cycbp

end

section

namespace EveryCaterpillar

open SimpleGraph

variable {V W : Type*} [Fintype V]

/-- A pair `x ≠ y` that is no edge of `G` is added in one round iff there is an injective map
`f` from the vertices of `T` that sends every edge of `T` to an edge of `G` or to the pair `xy`,
and sends some edge of `T` to `xy`: a copy of `T` in `G + xy` that uses `xy`. -/
theorem hStep_adj_iff (T : SimpleGraph W) (G : SimpleGraph V) {x y : V} (hne : x ≠ y)
    (hxy : ¬ G.Adj x y) :
    (FMS1.hStep T G).Adj x y ↔ ∃ f : W → V, Function.Injective f ∧
      (∀ a b, T.Adj a b → G.Adj (f a) (f b) ∨ (f a = x ∧ f b = y) ∨ (f a = y ∧ f b = x)) ∧
      ∃ a b, T.Adj a b ∧ f a = x ∧ f b = y := by
  have hG' : ∀ u v, (G ⊔ fromEdgeSet {s(x, y)}).Adj u v ↔
      G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
    intro u v
    rw [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr h.1
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
      · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hne.symm⟩
  have h1 : (FMS1.hStep T G).Adj x y ↔
      G.copyCount T < (G ⊔ fromEdgeSet {s(x, y)}).copyCount T := by
    show (G ⊔ fromEdgeSet {e : Sym2 V |
      (G ⊔ fromEdgeSet {e}).copyCount T > G.copyCount T}).Adj x y ↔ _
    rw [sup_adj, fromEdgeSet_adj, Set.mem_ofPred_eq, gt_iff_lt]
    simp [hxy, hne]
  rw [h1, FMS1.StepBridge.copyCount_lt_iff le_sup_left]
  constructor
  · rintro ⟨S, ⟨e⟩, u, v, huv, hn⟩
    have hS : S.Adj x y := by
      rcases (hG' u v).1 (S.adj_sub huv) with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd h hn
      · exact huv
      · exact huv.symm
    refine ⟨fun a => (e a).val, fun a b h => e.injective (Subtype.ext h), fun a b hab => ?_,
      e.symm ⟨x, S.edge_vert hS⟩, e.symm ⟨y, S.edge_vert hS.symm⟩, ?_, by simp, by simp⟩
    · exact (hG' _ _).1 (S.adj_sub ((e.map_adj_iff).2 hab))
    · exact (e.symm.map_adj_iff).2 hS
  · rintro ⟨f, hf, hadj, a, b, hab, ha, hb⟩
    let c : Copy T (G ⊔ fromEdgeSet {s(x, y)}) :=
      ⟨⟨f, fun {a b} h => (hG' _ _).2 (hadj a b h)⟩, hf⟩
    refine ⟨c.toSubgraph, ⟨c.isoToSubgraph⟩, x, y, ?_, hxy⟩
    simp only [Copy.toSubgraph, Subgraph.map_adj, Relation.Map, Subgraph.top_adj]
    exact ⟨a, b, hab, ha, hb⟩

/-- One round only adds edges. -/
theorem le_hStep (T : SimpleGraph W) (G : SimpleGraph V) : G ≤ FMS1.hStep T G :=
  le_sup_left

/-- `G_{i+1}` is one round applied to `G_i`. -/
theorem hProcess_succ (T : SimpleGraph W) (G : SimpleGraph V) (i : ℕ) :
    FMS1.hProcess T G (i + 1) = FMS1.hStep T (FMS1.hProcess T G i) := by
  rw [FMS1.hProcess, FMS1.hProcess, Function.iterate_succ_apply']

/-- `G_i` is contained in `G_j` for `i ≤ j`. -/
theorem hProcess_monotone (T : SimpleGraph W) (G : SimpleGraph V) :
    Monotone (FMS1.hProcess T G) :=
  monotone_nat_of_le_succ fun i => by rw [hProcess_succ]; exact le_hStep T _

/-- If `G_j = G_{j+1}`, the running time is at most `j`. -/
theorem runningTime_le_of_eq {T : SimpleGraph W} {G : SimpleGraph V} {j : ℕ}
    (h : FMS1.hProcess T G j = FMS1.hProcess T G (j + 1)) : FMS1.runningTime T G ≤ j :=
  Nat.sInf_le h

/-- If `G_j` is complete, the running time is at most `j`. -/
theorem runningTime_le_of_eq_top {T : SimpleGraph W} {G : SimpleGraph V} {j : ℕ}
    (h : FMS1.hProcess T G j = ⊤) : FMS1.runningTime T G ≤ j :=
  runningTime_le_of_eq
    (h.trans (top_le_iff.1 (h ▸ hProcess_monotone T G (Nat.le_succ j))).symm)

/-- Before the running time every round changes the graph. -/
theorem hProcess_ne_succ {T : SimpleGraph W} {G : SimpleGraph V} {i : ℕ}
    (h : i < FMS1.runningTime T G) : FMS1.hProcess T G i ≠ FMS1.hProcess T G (i + 1) :=
  fun he => absurd (runningTime_le_of_eq he) (not_le.2 h)

/-- Before the running time every round adds some pair. -/
theorem exists_new_adj {T : SimpleGraph W} {G : SimpleGraph V} {i : ℕ}
    (h : i < FMS1.runningTime T G) :
    ∃ x y, ¬ (FMS1.hProcess T G i).Adj x y ∧ (FMS1.hStep T (FMS1.hProcess T G i)).Adj x y := by
  by_contra hno
  push Not at hno
  refine hProcess_ne_succ h (le_antisymm (hProcess_monotone T G (Nat.le_succ i)) ?_)
  rw [hProcess_succ]
  intro x y hxy
  by_contra hn
  exact hno x y hn hxy

/-- A bound on the running time from every start graph bounds the maximum running time. -/
theorem maxRunningTime_le {T : SimpleGraph W} {n m : ℕ}
    (h : ∀ G : SimpleGraph (Fin n), FMS1.runningTime T G ≤ m) : FMS1.maxRunningTime T n ≤ m :=
  Finset.sup'_le _ _ fun G _ => h G

end EveryCaterpillar

end

section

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

end

section

namespace EveryCaterpillar

open SimpleGraph

variable {V W : Type*}

/-- For a pair `x ≠ y` that is no edge of `G`: it is added in one round iff there is a copy of `T`
through it. -/
theorem hStep_adj_iff_copy [Fintype V] (T : SimpleGraph W) (G : SimpleGraph V) {x y : V}
    (hne : x ≠ y) (hxy : ¬ G.Adj x y) :
    (FMS1.hStep T G).Adj x y ↔ ∃ ψ, IsCopyThrough T G x y ψ :=
  hStep_adj_iff T G hne hxy

/-- A pair with a copy of `T` through it is an edge after one round. -/
theorem IsCopyThrough.hStep_adj [Fintype V] {T : SimpleGraph W} {G : SimpleGraph V} {x y : V}
    {ψ : W → V} (h : IsCopyThrough T G x y ψ) : (FMS1.hStep T G).Adj x y := by
  by_cases hxy : G.Adj x y
  · exact le_hStep T G hxy
  · obtain ⟨a, b, hab, ha, hb⟩ := h.2.2
    have hne : x ≠ y := fun e => hab.ne (h.1 (by rw [ha, hb, e]))
    exact (hStep_adj_iff_copy T G hne hxy).2 ⟨ψ, h⟩

/-- The usual way to build a copy: name the edge `ab` of `T` that goes to the new pair, and check
the other edges. -/
theorem hStep_adj_of_edge [Fintype V] {T : SimpleGraph W} {G : SimpleGraph V} {ψ : W → V}
    (hinj : Function.Injective ψ) {a b : W} (hab : T.Adj a b)
    (h : ∀ c d, T.Adj c d → ¬ (c = a ∧ d = b) → ¬ (c = b ∧ d = a) → G.Adj (ψ c) (ψ d)) :
    (FMS1.hStep T G).Adj (ψ a) (ψ b) := by
  refine IsCopyThrough.hStep_adj (ψ := ψ) ⟨hinj, fun c d hcd => ?_, a, b, hab, rfl, rfl⟩
  by_cases h1 : c = a ∧ d = b
  · exact Or.inr (Or.inl ⟨by rw [h1.1], by rw [h1.2]⟩)
  by_cases h2 : c = b ∧ d = a
  · exact Or.inr (Or.inr ⟨by rw [h2.1], by rw [h2.2]⟩)
  exact Or.inl (h c d hcd h1 h2)

/-- If the first round changes the graph, then `G_1` contains a copy of `T`. -/
theorem exists_copy_of_pos [Fintype V] {T : SimpleGraph W} {G : SimpleGraph V}
    (h : 0 < FMS1.runningTime T G) :
    ∃ φ : W → V, Function.Injective φ ∧
      ∀ a b, T.Adj a b → (FMS1.hProcess T G 1).Adj (φ a) (φ b) := by
  obtain ⟨x, y, hn, hs⟩ := exists_new_adj h
  obtain ⟨φ, hφ⟩ := (hStep_adj_iff_copy T _ hs.ne hn).1 hs
  rw [← hProcess_succ] at hs
  refine ⟨φ, hφ.1, fun a b hab => ?_⟩
  rcases hφ.2.1 a b hab with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hProcess_monotone T G (Nat.zero_le 1) h1
  · rw [h1, h2]; exact hs
  · rw [h1, h2]; exact hs.symm

/-- To bound the running time by `N` one may assume that no round before `N` is stable. -/
theorem runningTime_le_of_forall_ne [Fintype V] {T : SimpleGraph W} {G : SimpleGraph V} {N : ℕ}
    (h : (∀ j < N, FMS1.hProcess T G j ≠ FMS1.hProcess T G (j + 1)) →
      FMS1.hProcess T G N = ⊤) : FMS1.runningTime T G ≤ N := by
  by_contra hN
  exact hN (runningTime_le_of_eq_top (h fun j hj => hProcess_ne_succ (hj.trans (not_le.1 hN))))

/-- Extension of a partial map: if `f` is injective on `A`, and `Z` avoids `f(A)` and has room for the
vertices outside `A`, then there is an injective map that agrees with `f` on `A` and sends all other
vertices into `Z`. -/
theorem exists_extend [Fintype W] (A : Finset W) (f : W → V) (Z : Finset V)
    (hf : Set.InjOn f A) (hZ : ∀ a ∈ A, f a ∉ Z) (hcard : Fintype.card W ≤ A.card + Z.card) :
    ∃ ψ : W → V, Function.Injective ψ ∧ (∀ a ∈ A, ψ a = f a) ∧ ∀ a, a ∉ A → ψ a ∈ Z := by
  classical
  have h1 : Fintype.card {a // a ∉ A} ≤ Fintype.card Z := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le h1
  refine ⟨fun a => if h : a ∈ A then f a else (g ⟨a, h⟩).1, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp only [ha, hb, dite_true, dite_false] at hab
    · exact hf ha hb hab
    · exact absurd (hab ▸ (g ⟨b, hb⟩).2) (hZ a ha)
    · exact absurd (hab ▸ (g ⟨a, ha⟩).2) (hZ b hb)
    · exact congrArg Subtype.val (g.injective (Subtype.ext hab))
  · intro a ha
    simp [ha]
  · intro a ha
    simp [ha]

/-- Leaf swap: let `φ` be a copy of `T` in `G`, `ab` an edge of `T` and `w` a vertex outside the image
of `φ`. If `w` is adjacent to `φ c` for every neighbour `c ≠ b` of `a`, then `φ b` and `w` are adjacent
after one round. -/
theorem hStep_adj_of_swap [Fintype V] {T : SimpleGraph W} {G : SimpleGraph V} {φ : W → V}
    (hinj : Function.Injective φ) (hφ : ∀ a b, T.Adj a b → G.Adj (φ a) (φ b)) {a b : W}
    (hab : T.Adj a b) {w : V} (hw : ∀ c, φ c ≠ w)
    (h : ∀ c, T.Adj a c → c ≠ b → G.Adj (φ c) w) : (FMS1.hStep T G).Adj (φ b) w := by
  classical
  have key := hStep_adj_of_edge (T := T) (G := G) (ψ := Function.update φ a w) (a := b) (b := a)
    (fun c d hcd => ?_) hab.symm (fun c d hcd h1 h2 => ?_)
  · simpa [Function.update_of_ne hab.ne'] using key
  · by_cases hc : c = a <;> by_cases hd : d = a
    · rw [hc, hd]
    · subst hc
      rw [Function.update_self, Function.update_of_ne hd] at hcd
      exact absurd hcd.symm (hw d)
    · subst hd
      rw [Function.update_self, Function.update_of_ne hc] at hcd
      exact absurd hcd (hw c)
    · rw [Function.update_of_ne hc, Function.update_of_ne hd] at hcd
      exact hinj hcd
  · by_cases hc : c = a
    · subst hc
      have hd : d ≠ b := fun e => h2 ⟨rfl, e⟩ |>.elim
      rw [Function.update_self, Function.update_of_ne hcd.ne']
      exact (h d hcd hd).symm
    · by_cases hd : d = a
      · subst hd
        have hcb : c ≠ b := fun e => h1 ⟨e, rfl⟩
        rw [Function.update_self, Function.update_of_ne hc]
        exact h c hcd.symm hcb
      · rw [Function.update_of_ne hc, Function.update_of_ne hd]
        exact hφ c d hcd

/-- Hub: let `T` be a tree on at least two vertices, `Z` a clique of `G` with at least `|T| - 2`
vertices, `x ≠ y` outside `Z`, and `x` adjacent to all of `Z`. Then `x` and `y` are adjacent after one
round. -/
theorem hStep_adj_of_hub [Fintype V] [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    (h2 : 2 ≤ Fintype.card W) {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) (Z : Finset V)
    (hx : ∀ z ∈ Z, G.Adj x z) (hy : y ∉ Z) (hZ : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → G.Adj z z')
    (hcard : Fintype.card W ≤ Z.card + 2) : (FMS1.hStep T G).Adj x y := by
  classical
  haveI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.1 h2
  obtain ⟨q, hq⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨a, ha, hau⟩ := (degree_eq_one_iff_existsUnique_adj).1 hq
  have hqa : q ≠ a := ha.ne
  have hxZ : x ∉ Z := fun h => G.loopless.irrefl x (hx x h)
  obtain ⟨ψ, hinj, hA, hB⟩ := exists_extend ({a, q} : Finset W) (fun c => if c = a then x else y) Z
    (by
      intro c hc d hd hcd
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hc hd
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp_all)
    (by
      intro c hc
      split
      · exact hxZ
      · exact hy)
    (by rw [Finset.card_pair hqa.symm]; omega)
  have e1 : ψ a = x := by rw [hA a (by simp)]; simp
  have e2 : ψ q = y := by rw [hA q (by simp)]; simp [hqa]
  rw [← e1, ← e2]
  refine hStep_adj_of_edge hinj ha.symm fun c d hcd h1 h2' => ?_
  have hc : c ≠ q := by
    rintro rfl
    exact h2' ⟨rfl, hau d hcd⟩
  have hd : d ≠ q := by
    rintro rfl
    exact h1 ⟨hau c hcd.symm, rfl⟩
  by_cases hca : c = a
  · subst hca
    rw [e1]
    exact hx _ (hB d (by simp [hcd.ne', hd]))
  · by_cases hda : d = a
    · subst hda
      rw [e1]
      exact (hx _ (hB c (by simp [hca, hc]))).symm
    · exact hZ _ (hB c (by simp [hca, hc])) _ (hB d (by simp [hda, hd])) (hinj.ne hcd.ne)

/-- One round of a pattern is contained in one round of an isomorphic pattern. -/
theorem hStep_le_of_iso [Fintype V] {W' : Type*} {T : SimpleGraph W} {T' : SimpleGraph W'}
    (e : T ≃g T') (G : SimpleGraph V) : FMS1.hStep T G ≤ FMS1.hStep T' G := by
  intro x y hxy
  by_cases hG : G.Adj x y
  · exact le_hStep T' G hG
  · obtain ⟨ψ, h1, h2, a, b, hab, ha, hb⟩ := (hStep_adj_iff_copy T G hxy.ne hG).1 hxy
    exact IsCopyThrough.hStep_adj (ψ := ψ ∘ e.symm)
      ⟨h1.comp e.symm.injective, fun c d hcd => h2 _ _ (e.symm.map_adj_iff.2 hcd),
        e a, e b, e.map_adj_iff.2 hab, by simp [ha], by simp [hb]⟩

/-- Isomorphic patterns have the same process. -/
theorem hProcess_congr_iso [Fintype V] {W' : Type*} {T : SimpleGraph W} {T' : SimpleGraph W'}
    (e : T ≃g T') (G : SimpleGraph V) (i : ℕ) : FMS1.hProcess T G i = FMS1.hProcess T' G i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [hProcess_succ, hProcess_succ, ih]
    exact le_antisymm (hStep_le_of_iso e _) (hStep_le_of_iso e.symm _)

/-- Isomorphic patterns have the same running time. -/
theorem runningTime_congr_iso [Fintype V] {W' : Type*} {T : SimpleGraph W} {T' : SimpleGraph W'}
    (e : T ≃g T') (G : SimpleGraph V) : FMS1.runningTime T G = FMS1.runningTime T' G := by
  simp only [FMS1.runningTime, hProcess_congr_iso e]

/-- A pattern without edges adds nothing. -/
theorem runningTime_bot [Fintype V] (G : SimpleGraph V) :
    FMS1.runningTime (⊥ : SimpleGraph W) G = 0 := by
  by_contra h
  obtain ⟨x, y, hn, hs⟩ := exists_new_adj (Nat.pos_of_ne_zero h)
  obtain ⟨ψ, hψ⟩ := (hStep_adj_iff_copy _ _ hs.ne hn).1 hs
  obtain ⟨a, b, hab, -⟩ := hψ.2.2
  exact hab

/-- A frame stays a frame when edges are added. -/
theorem IsFrame.mono {T : SimpleGraph W} {U : Finset W} {φ : W → V} {G G' : SimpleGraph V}
    (h : IsFrame T U φ G) (hG : G ≤ G') : IsFrame T U φ G' :=
  ⟨h.injective, fun a ha b hb hab => hG (h.inner a ha b hb hab),
    fun u hu w hw => hG (h.outer u hu w hw)⟩

end EveryCaterpillar

end

section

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

end

section

namespace EveryCaterpillar

open SimpleGraph

variable {k : ℕ} {l : ℕ → ℕ}

/-- Two spine vertices are adjacent when they are consecutive. -/
theorem cat_adj_spine (i j : Fin k) :
    (Cat k l).Adj (.inl i) (.inl j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl

/-- A spine vertex is adjacent to its own leaves. -/
theorem cat_adj_leaf (i : Fin k) (x : Σ i : Fin k, Fin (l i)) :
    (Cat k l).Adj (.inl i) (.inr x) ↔ x.1 = i := Iff.rfl

/-- A leaf is adjacent to its own spine vertex. -/
theorem cat_leaf_adj (i : Fin k) (x : Σ i : Fin k, Fin (l i)) :
    (Cat k l).Adj (.inr x) (.inl i) ↔ x.1 = i := Iff.rfl

/-- Two leaves are not adjacent. -/
theorem cat_leaf_leaf (x y : Σ i : Fin k, Fin (l i)) :
    ¬ (Cat k l).Adj (.inr x) (.inr y) := id

/-- A spine vertex is in the cover when its `gap` is even. -/
theorem inl_mem_catCover (i : Fin k) :
    (Sum.inl i : CatVert k l) ∈ catCover k l ↔ Even (gap l i) := by
  simp [catCover]

/-- Leaves are not in the cover. -/
theorem inr_notMem_catCover (x : Σ i : Fin k, Fin (l i)) :
    (Sum.inr x : CatVert k l) ∉ catCover k l := by
  simp [catCover]

/-- A position with a leaf has `gap` zero. -/
theorem gap_of_hairy {i : ℕ} (h : 1 ≤ l i) : gap l i = 0 := by
  cases i with
  | zero => rfl
  | succ i => rw [gap, if_neg (by omega)]

/-- At a position without a leaf `gap` grows by one. -/
theorem gap_succ_of_bald {i : ℕ} (h : l (i + 1) = 0) : gap l (i + 1) = gap l i + 1 := by
  rw [gap, if_pos h]

/-- `gap` is at most the position. -/
theorem gap_le (l : ℕ → ℕ) (i : ℕ) : gap l i ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [gap]; split <;> omega

/-- Where `gap` is positive, the position has no leaf and the position before has `gap` one less. -/
theorem gap_pos {i : ℕ} (h : 1 ≤ gap l i) :
    ∃ j, i = j + 1 ∧ l i = 0 ∧ gap l i = gap l j + 1 := by
  cases i with
  | zero => exact absurd h (by simp [gap])
  | succ i =>
    have h0 : l (i + 1) = 0 := by
      by_contra hc
      rw [gap_of_hairy (by omega)] at h
      omega
    exact ⟨i, rfl, h0, gap_succ_of_bald h0⟩

/-- Half of `gap` is at most the number of earlier positions with even `gap ≥ 2`. -/
theorem half_gap_le (l : ℕ → ℕ) (i : ℕ) :
    gap l i / 2 ≤ ((Finset.range (i + 1)).filter fun j => 2 ≤ gap l j ∧ Even (gap l j)).card := by
  induction i with
  | zero => simp [gap]
  | succ i ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h0 : l (i + 1) = 0
    · have e := gap_succ_of_bald h0
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
        omega
      · have : ¬ (2 ≤ gap l (i + 1) ∧ gap l (i + 1) % 2 = 0) := by rwa [← Nat.even_iff]
        omega
    · rw [gap_of_hairy (show 1 ≤ l (i + 1) by omega)]
      simp

/-- Half of `gap` at a spine position is at most `baldCount`. -/
theorem half_gap_le_baldCount (i : Fin k) : gap l i / 2 ≤ baldCount k l := by
  refine (half_gap_le l i).trans ?_
  rw [baldCount]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := Fin.val))
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hj
  have := i.isLt
  exact Finset.mem_image.2 ⟨⟨j, by omega⟩, by simpa using hj.2, rfl⟩

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

variable {W : Type*} [Finite W] {T : SimpleGraph W} {k : ℕ} {v : Fin k → W}

/-- A leaf hangs at exactly one spine vertex. -/
theorem spine_leaf_unique (h : IsSpine T v) (x : W) (hx : IsLeaf T x) : ∃! i, T.Adj (v i) x := by
  have z0 := (h.mem_range_iff (v ⟨0, h.one_le⟩)).1 ⟨_, rfl⟩
  have hne : x ≠ v ⟨0, h.one_le⟩ := fun e => z0 (e ▸ hx)
  obtain ⟨p⟩ := h.isTree.1.preconnected x (v ⟨0, h.one_le⟩)
  have hy : ∃ y, T.Adj x y := by
    cases p with
    | nil => exact absurd rfl hne
    | cons a _ => exact ⟨_, a⟩
  obtain ⟨y, hy⟩ := hy
  have hyl : ¬ IsLeaf T y := by
    intro hyl
    have cl : ∀ {a b} (q : T.Walk a b), a = x ∨ a = y → b = x ∨ b = y := by
      intro a b q
      induction q with
      | nil => exact id
      | cons ad _ ih =>
        rintro (rfl | rfl)
        · exact ih (Or.inr (hx ad hy))
        · exact ih (Or.inl (hyl ad hy.symm))
    rcases cl p (Or.inl rfl) with e | e
    · exact hne e.symm
    · exact z0 (e ▸ hyl)
  obtain ⟨i, rfl⟩ := (h.mem_range_iff y).2 hyl
  exact ⟨i, hy.symm, fun j hj => h.injective (hx hj.symm hy)⟩

/-- The first and the last spine vertex have a leaf (also when `k = 1`). -/
theorem spine_end_hairy (h : IsSpine T v) (e : Fin k) (he : e.val = 0 ∨ e.val + 1 = k) :
    1 ≤ leafCount T (v e) := by
  have hn := (h.mem_range_iff (v e)).1 ⟨_, rfl⟩
  rw [IsLeaf, Set.not_subsingleton_iff] at hn
  obtain ⟨a, ha, b, hb, hab⟩ := hn
  refine (Set.ncard_pos (Set.toFinite _)).2 ?_
  by_contra hc
  have key : ∀ x, T.Adj (v e) x → ∃ i, v i = x := fun x hx => by
    by_contra hx'
    exact hc ⟨x, hx, not_not.1 fun hl => hx' ((h.mem_range_iff x).2 hl)⟩
  obtain ⟨i, rfl⟩ := key a ha
  obtain ⟨j, rfl⟩ := key b hb
  have h1 := pathGraph_adj.1 ((h.adj_iff _ _).1 ha)
  have h2 := pathGraph_adj.1 ((h.adj_iff _ _).1 hb)
  have hi := i.isLt
  have hj := j.isLt
  exact hab (congrArg v (Fin.ext (by omega)))

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- Every caterpillar is one of the concrete graphs `Cat k l`. If `T` is a caterpillar whose spine has `k`
vertices (`k ≥ 1`), then there are leaf counts `l` such that `T` is isomorphic to `Cat k l`, and the
first and the last spine vertex have at least one leaf. -/
theorem lem_cat_iso {W : Type*} [Finite W] (T : SimpleGraph W) (k : ℕ)
    (hT : IsCaterpillarOfSpine T k) :
    ∃ l : ℕ → ℕ, 1 ≤ l 0 ∧ 1 ≤ l (k - 1) ∧ Nonempty (T ≃g Cat k l) := by
  obtain ⟨v, h⟩ := hT
  have hk := h.one_le
  let l : ℕ → ℕ := fun i => if hi : i < k then leafCount T (v ⟨i, hi⟩) else 0
  have hl : ∀ i : Fin k, l i = leafCount T (v i) := fun i => dif_pos i.isLt
  have he : ∀ i : Fin k, Nonempty (Fin (l i) ≃ {u // T.Adj (v i) u ∧ IsLeaf T u}) := by
    intro i
    exact ⟨(Finite.equivFinOfCardEq (hl i).symm).symm⟩
  let e : ∀ i : Fin k, Fin (l i) ≃ {u // T.Adj (v i) u ∧ IsLeaf T u} := fun i => (he i).some
  let f : CatVert k l → W := Sum.elim v fun x => (e x.1 x.2).1
  have hx : ∀ x : (Σ i : Fin k, Fin (l i)), T.Adj (v x.1) (f (.inr x)) ∧ IsLeaf T (f (.inr x)) :=
    fun x => (e x.1 x.2).2
  have hv : ∀ i, ¬ IsLeaf T (v i) := fun i => (h.mem_range_iff _).1 ⟨i, rfl⟩
  have hinj : Function.Injective f := by
    rintro (i | x) (j | y) hxy
    · exact congrArg Sum.inl (h.injective hxy)
    · exact absurd ((show v i = f (.inr y) from hxy) ▸ (hx y).2) (hv i)
    · exact absurd ((show v j = f (.inr x) from hxy.symm) ▸ (hx x).2) (hv j)
    · have h1 : x.1 = y.1 :=
        (spine_leaf_unique h _ (hx x).2).unique (hx x).1 (hxy ▸ (hx y).1)
      rcases x with ⟨i, a⟩
      rcases y with ⟨j, b⟩
      obtain rfl : i = j := h1
      have h2 : a = b := (e i).injective (Subtype.ext hxy)
      rw [h2]
  have hsurj : Function.Surjective f := by
    intro w
    by_cases hw : IsLeaf T w
    · obtain ⟨i, hi, -⟩ := spine_leaf_unique h w hw
      refine ⟨.inr ⟨i, (e i).symm ⟨w, hi, hw⟩⟩, ?_⟩
      change ((e i) ((e i).symm ⟨w, hi, hw⟩)).1 = w
      rw [Equiv.apply_symm_apply]
    · obtain ⟨i, hi⟩ := (h.mem_range_iff w).2 hw
      exact ⟨.inl i, hi⟩
  have hadj : ∀ a b, T.Adj (f a) (f b) ↔ (Cat k l).Adj a b := by
    have hsl : ∀ i x, T.Adj (v i) (f (.inr x)) ↔ x.1 = i := by
      intro i x
      constructor
      · exact fun ha => (spine_leaf_unique h _ (hx x).2).unique (hx x).1 ha
      · rintro rfl
        exact (hx x).1
    rintro (i | x) (j | y)
    · exact (h.adj_iff i j).trans pathGraph_adj
    · exact hsl i y
    · exact (T.adj_comm _ _).trans (hsl j x)
    · refine iff_of_false ?_ (cat_leaf_leaf x y)
      intro ha
      have : f (.inr y) = v x.1 := (hx x).2 ha (hx x).1.symm
      exact hv x.1 (this ▸ (hx y).2)
  refine ⟨l, ?_, ?_, ⟨RelIso.symm ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, ?_⟩⟩⟩
  · rw [hl ⟨0, hk⟩]
    exact spine_end_hairy h _ (Or.inl rfl)
  · rw [hl ⟨k - 1, by omega⟩]
    exact spine_end_hairy h _ (Or.inr (Nat.sub_add_cancel hk))
  · intro a b
    exact hadj a b

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

variable {k : ℕ} {l : ℕ → ℕ}

/-- Membership in `exits`. -/
theorem mem_exits_iff {W : Type*} [Fintype W] {T : SimpleGraph W} {U : Finset W} {u x : W} :
    x ∈ exits T U u ↔ T.Adj u x ∧ x ∉ U := by
  simp [exits]

/-- If the first position has a leaf, every position with `gap` zero has one. -/
theorem hairy_of_gap (h0 : 1 ≤ l 0) {i : ℕ} (h : gap l i = 0) : 1 ≤ l i := by
  cases i with
  | zero => exact h0
  | succ i =>
    by_contra hc
    have := gap_succ_of_bald (l := l) (i := i) (by omega)
    omega

/-- The leaf number `0` at a spine vertex with a leaf is an exit whose only neighbour is that vertex. -/
theorem cat_leaf_exit (i : Fin k) (h : 1 ≤ l i) :
    (Sum.inr ⟨i, ⟨0, h⟩⟩ : CatVert k l) ∉ catCover k l ∧
    (Cat k l).Adj (.inl i) (.inr ⟨i, ⟨0, h⟩⟩) ∧
    ∀ c, (Cat k l).Adj (.inr ⟨i, ⟨0, h⟩⟩) c → c = .inl i := by
  refine ⟨inr_notMem_catCover _, (cat_adj_leaf _ _).2 rfl, ?_⟩
  rintro (c | c) hc
  · exact congrArg Sum.inl ((cat_leaf_adj _ _).1 hc).symm
  · exact absurd hc (cat_leaf_leaf _ _)

/-- A spine vertex with a leaf has a leaf exit. -/
theorem cat_hasLeafExit (i : Fin k) (h : 1 ≤ l i) :
    HasLeafExit (Cat k l) (catCover k l) (.inl i) :=
  ⟨_, cat_leaf_exit i h⟩

/-- The neighbours of a spine vertex without a leaf are spine vertices next to it. -/
theorem cat_bald_adj {i : Fin k} (h : l i = 0) {y : CatVert k l} (hy : (Cat k l).Adj (.inl i) y) :
    ∃ j : Fin k, y = .inl j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  rcases y with j | y
  · exact ⟨j, rfl, (cat_adj_spine _ _).1 hy⟩
  · have e := (cat_adj_leaf _ _).1 hy
    have hl : l y.1 = 0 := by rw [e, h]
    have := y.2.isLt
    omega

/-- Not in case H, a spine vertex with a leaf has at least three exits. -/
theorem three_le_exits (hH : ¬ CaseH k l) (i : Fin k) (h : 1 ≤ l i) :
    3 ≤ (exits (Cat k l) (catCover k l) (.inl i)).card := by
  by_contra hc
  exact hH (Or.inr ⟨i, h, by omega⟩)

/-- Not in case H and with a leaf at the last position, a cover vertex without a leaf has both spine
neighbours outside the cover: it has exactly two exits and no neighbour in the cover. -/
theorem bald_exits (h1 : 1 ≤ l (k - 1)) (hH : ¬ CaseH k l) (i : Fin k) (h2 : 2 ≤ gap l i)
    (he : Even (gap l i)) :
    IsLoneIn (Cat k l) (catCover k l) (.inl i) ∧
      (exits (Cat k l) (catCover k l) (.inl i)).card = 2 := by
  obtain ⟨j, hj, hl, hg⟩ := gap_pos (l := l) (i := i) (by omega)
  have hi := i.isLt
  have hne : i.val ≠ k - 1 := by
    intro e
    rw [e] at hl
    omega
  have hs : l (i.val + 1) = 0 := by
    by_contra hc
    exact hH (Or.inl ⟨i, by omega, h2, he, by omega⟩)
  have hgs := gap_succ_of_bald hs
  rw [Nat.even_iff] at he
  have ha : (Sum.inl ⟨j, by omega⟩ : CatVert k l) ∉ catCover k l := by
    rw [inl_mem_catCover, Nat.even_iff]
    simp only
    omega
  have hb : (Sum.inl ⟨i.val + 1, by omega⟩ : CatVert k l) ∉ catCover k l := by
    rw [inl_mem_catCover, Nat.even_iff]
    simp only
    omega
  have key : ∀ y, (Cat k l).Adj (.inl i) y →
      y = .inl ⟨j, by omega⟩ ∨ y = .inl ⟨i.val + 1, by omega⟩ := by
    intro y hy
    obtain ⟨m, rfl, hm | hm⟩ := cat_bald_adj hl hy
    · exact Or.inr (congrArg Sum.inl (Fin.ext hm.symm))
    · exact Or.inl (congrArg Sum.inl (Fin.ext (by simp only; omega)))
  constructor
  · intro c hc hy
    rcases key c hy with rfl | rfl
    · exact ha hc
    · exact hb hc
  · classical
    have e : exits (Cat k l) (catCover k l) (.inl i) =
        {.inl ⟨j, by omega⟩, .inl ⟨i.val + 1, by omega⟩} := by
      ext y
      rw [mem_exits_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => key y h.1
      · rintro (rfl | rfl)
        · exact ⟨(cat_adj_spine _ _).2 (Or.inr hj.symm), ha⟩
        · exact ⟨(cat_adj_spine _ _).2 (Or.inl rfl), hb⟩
    rw [e, Finset.card_pair]
    intro h
    have := congrArg Fin.val (Sum.inl.inj h)
    simp only at this
    omega

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- Spreading: if `φ` is a copy of `T` in `G_j`, then `φ u` is adjacent in `G_{j + r u}` to every
vertex outside the image of `φ`. -/
theorem spread_outside {V W : Type*} [Fintype V] {T : SimpleGraph W} {U : Finset W}
    {r : W → ℕ} (hU : IsRankedCover T U r) {G : SimpleGraph V}
    {j : ℕ} {φ : W → V} (hinj : Function.Injective φ)
    (hφ : ∀ a b, T.Adj a b → (FMS1.hProcess T G j).Adj (φ a) (φ b)) {w : V}
    (hw : w ∉ Set.range φ) :
    ∀ n, ∀ u ∈ U, r u = n → (FMS1.hProcess T G (j + n)).Adj (φ u) w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hu hn
    obtain ⟨x, hxU, hux, hx⟩ := hU.exit u hu
    have h1 := hU.one_le u hu
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [← Nat.add_assoc, hProcess_succ]
    refine hStep_adj_of_swap hinj
      (fun a b hab => hProcess_monotone T G (Nat.le_add_right j m) (hφ a b hab)) hux.symm
      (fun c hc => hw ⟨c, hc⟩) fun c hxc hcu => ?_
    have hc : c ∈ U := by
      rcases hU.cover hxc with h | h
      · exact absurd h hxU
      · exact h
    have hr := hx c hxc hcu
    exact hProcess_monotone T G (by omega : j + r c ≤ j + m) (ih (r c) (by omega) c hc rfl)

/-- Spreading from a copy along a ranked cover. Let `φ` be a copy of `T` in `G_j`, where `G_i` is the
`T`-process from `G`, and let `(U, r)` be a ranked cover of `T` with all ranks at most `ρ`.

* Every `φ u`, `u ∈ U`, is adjacent in `G_{j + r u}` to every vertex outside the image of `φ`.
* If the host has more vertices than `T`, then `φ` frames `U` in `G_{j + 2ρ}`: every `φ u`, `u ∈ U`,
  is adjacent there to every vertex outside `φ(U)`. -/
theorem lem_spread {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W) (U : Finset W)
    (r : W → ℕ) (hU : IsRankedCover T U r) (ρ : ℕ) (hρ : ∀ u ∈ U, r u ≤ ρ) (G : SimpleGraph V)
    (j : ℕ) (φ : W → V) (hinj : Function.Injective φ)
    (hφ : ∀ a b, T.Adj a b → (FMS1.hProcess T G j).Adj (φ a) (φ b)) :
    (∀ u ∈ U, ∀ w, w ∉ Set.range φ → (FMS1.hProcess T G (j + r u)).Adj (φ u) w) ∧
    (Fintype.card W < Fintype.card V → IsFrame T U φ (FMS1.hProcess T G (j + 2 * ρ))) := by
  classical
  refine ⟨fun u hu w hw => spread_outside hU hinj hφ hw _ u hu rfl, fun hn => ⟨hinj, ?_, ?_⟩⟩
  · intro a _ b _ hab
    exact hProcess_monotone T G (Nat.le_add_right j _) (hφ a b hab)
  · intro u hu w hw
    by_cases hr : w ∈ Set.range φ
    · obtain ⟨x, rfl⟩ := hr
      have hxU : x ∉ U := fun h => hw ⟨x, h, rfl⟩
      obtain ⟨w', hw'⟩ : ∃ w', w' ∉ Set.range φ := by
        by_contra hno
        push Not at hno
        exact absurd (Fintype.card_le_of_surjective φ hno) (not_le.2 hn)
      have key : ∀ c, T.Adj x c → (FMS1.hProcess T G (j + ρ)).Adj (φ c) w' := by
        intro c hc
        have hcU : c ∈ U := by
          rcases hU.cover hc with h | h
          · exact absurd h hxU
          · exact h
        exact hProcess_monotone T G (Nat.add_le_add_left (hρ c hcU) j)
          (spread_outside hU hinj hφ hw' _ c hcU rfl)
      have hinj' : Function.Injective (Function.update φ x w') := by
        intro c d hcd
        by_cases hc : c = x <;> by_cases hd : d = x
        · rw [hc, hd]
        · subst hc
          rw [Function.update_self, Function.update_of_ne hd] at hcd
          exact absurd ⟨d, hcd.symm⟩ hw'
        · subst hd
          rw [Function.update_self, Function.update_of_ne hc] at hcd
          exact absurd ⟨c, hcd⟩ hw'
        · rw [Function.update_of_ne hc, Function.update_of_ne hd] at hcd
          exact hinj hcd
      have hcopy : ∀ a b, T.Adj a b → (FMS1.hProcess T G (j + ρ)).Adj
          (Function.update φ x w' a) (Function.update φ x w' b) := by
        intro a b hab
        by_cases ha : a = x
        · subst ha
          rw [Function.update_self, Function.update_of_ne hab.ne']
          exact (key b hab).symm
        · by_cases hb : b = x
          · subst hb
            rw [Function.update_self, Function.update_of_ne ha]
            exact key a hab.symm
          · rw [Function.update_of_ne ha, Function.update_of_ne hb]
            exact hProcess_monotone T G (Nat.le_add_right j ρ) (hφ a b hab)
      have hout : φ x ∉ Set.range (Function.update φ x w') := by
        rintro ⟨c, hc⟩
        by_cases h : c = x
        · subst h
          rw [Function.update_self] at hc
          exact hw' ⟨c, hc.symm⟩
        · rw [Function.update_of_ne h] at hc
          exact h (hinj hc)
      have hfin := spread_outside hU hinj' hcopy hout _ u hu rfl
      rw [Function.update_of_ne (fun e => hxU (e ▸ hu) : u ≠ x)] at hfin
      have := hρ u hu
      exact hProcess_monotone T G (by omega : j + ρ + r u ≤ j + 2 * ρ) hfin
    · have := hρ u hu
      exact hProcess_monotone T G (by omega : j + r u ≤ j + 2 * ρ)
        (spread_outside hU hinj hφ hr _ u hu rfl)

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- The pair `yy'` outside the image of the copy `φ` is added in one round, by the map `ψ` that sends
`u` to `y`, `x` to `y'`, possibly one leaf at `u` to `φ u`, and agrees with `φ` elsewhere. -/
theorem outside_pair_step {V W : Type*} [Fintype V] {T : SimpleGraph W} {U : Finset W}
    (hU : T.IsVertexCover (U : Set W)) {H : SimpleGraph V} {φ ψ : W → V}
    (hφ : ∀ a b, T.Adj a b → H.Adj (φ a) (φ b))
    (hout : ∀ v ∈ U, ∀ w, w ∉ Set.range φ → H.Adj (φ v) w)
    {u x : W} (hu : u ∈ U) (hx : x ∉ U) (hux : T.Adj u x) (hinj : Function.Injective ψ)
    (hy : ψ u ∉ Set.range φ) (hy' : ψ x ∉ Set.range φ)
    (h : ∀ c, c ≠ u → c ≠ x → (ψ c = φ c ∧ (T.Adj u c → c ∈ U)) ∨
      (ψ c = φ u ∧ ∀ d, T.Adj c d → d = u)) :
    (FMS1.hStep T H).Adj (ψ u) (ψ x) := by
  have hA : ∀ d, T.Adj u d → d ≠ x → H.Adj (ψ d) (ψ u) := by
    intro d hd hdx
    rcases h d hd.ne' hdx with ⟨e, hdU⟩ | ⟨e, -⟩
    · rw [e]; exact hout d (hdU hd) _ hy
    · rw [e]; exact hout u hu _ hy
  have hB : ∀ d, T.Adj x d → d ≠ u → H.Adj (ψ d) (ψ x) := by
    intro d hd hdu
    have hdU : d ∈ U := by
      rcases hU hd with h' | h'
      · exact absurd h' hx
      · exact h'
    rcases h d hdu hd.ne' with ⟨e, -⟩ | ⟨-, e⟩
    · rw [e]; exact hout d hdU _ hy'
    · exact absurd (e x hd.symm) hux.ne'
  refine hStep_adj_of_edge hinj hux fun c d hcd h1 h2 => ?_
  by_cases hcu : c = u
  · subst hcu
    exact (hA d hcd fun e => h1 ⟨rfl, e⟩).symm
  by_cases hcx : c = x
  · subst hcx
    exact (hB d hcd fun e => h2 ⟨rfl, e⟩).symm
  by_cases hdu : d = u
  · subst hdu
    exact hA c hcd.symm hcx
  by_cases hdx : d = x
  · subst hdx
    exact hB c hcd.symm hcu
  rcases h c hcu hcx with ⟨e, -⟩ | ⟨-, e⟩
  · rcases h d hdu hdx with ⟨e', -⟩ | ⟨-, e'⟩
    · rw [e, e']; exact hφ c d hcd
    · exact absurd (e' c hcd.symm) hcu
  · exact absurd (e d hcd) hdu

/-- Two distinct vertices outside the image of the copy are adjacent after one more round. -/
theorem outside_clique_step {V W : Type*} [Fintype V] {T : SimpleGraph W} {U : Finset W}
    (hU : T.IsVertexCover (U : Set W)) {H : SimpleGraph V} {φ : W → V}
    (hφi : Function.Injective φ)
    (hφ : ∀ a b, T.Adj a b → H.Adj (φ a) (φ b))
    (hout : ∀ v ∈ U, ∀ w, w ∉ Set.range φ → H.Adj (φ v) w)
    {u x : W} (hu : u ∈ U) (hx : x ∉ U) (hux : T.Adj u x)
    (hexit : (∀ y, T.Adj u y → y ∉ U → y = x) ∨
      ∃ x', x' ≠ x ∧ x' ∉ U ∧ T.Adj u x' ∧ (∀ c, T.Adj x' c → c = u) ∧
        ∀ y, T.Adj u y → y ∉ U → y = x ∨ y = x')
    {y y' : V} (hy : y ∉ Set.range φ) (hy' : y' ∉ Set.range φ) (hne : y ≠ y') :
    (FMS1.hStep T H).Adj y y' := by
  classical
  have hy1 : ∀ c, φ c ≠ y := fun c e => hy ⟨c, e⟩
  have hy1' : ∀ c, φ c ≠ y' := fun c e => hy' ⟨c, e⟩
  have hxu : x ≠ u := hux.ne'
  rcases hexit with h | ⟨x', hx'x, -, hux', hleaf, h⟩
  · have key := outside_pair_step (ψ := fun c => if c = u then y else if c = x then y' else φ c)
      hU hφ hout hu hx hux ?_ (by simpa using hy) (by simpa [hxu] using hy') ?_
    · simpa [hxu] using key
    · intro c d hcd
      dsimp only at hcd
      split_ifs at hcd with h1 h2 h3 h4 h5 h6 h7 h8
      all_goals first
        | exact hφi hcd
        | exact absurd hcd hne
        | exact absurd hcd.symm hne
        | exact absurd hcd (hy1 _)
        | exact absurd hcd.symm (hy1 _)
        | exact absurd hcd (hy1' _)
        | exact absurd hcd.symm (hy1' _)
        | simp_all
    · intro c hcu hcx
      refine Or.inl ⟨by simp [hcu, hcx], fun huc => ?_⟩
      by_contra hc
      exact hcx (h c huc hc)
  · have hx'u : x' ≠ u := hux'.ne'
    have key := outside_pair_step
      (ψ := fun c => if c = u then y else if c = x then y' else if c = x' then φ u else φ c)
      hU hφ hout hu hx hux ?_ (by simpa using hy) (by simpa [hxu] using hy') ?_
    · simpa [hxu] using key
    · intro c d hcd
      dsimp only at hcd
      split_ifs at hcd
      all_goals first
        | exact hφi hcd
        | exact absurd hcd hne
        | exact absurd hcd.symm hne
        | exact absurd hcd (hy1 _)
        | exact absurd hcd.symm (hy1 _)
        | exact absurd hcd (hy1' _)
        | exact absurd hcd.symm (hy1' _)
        | exact absurd (hφi hcd).symm ‹_›
        | exact absurd (hφi hcd) ‹_›
        | simp_all
    · intro c hcu hcx
      by_cases hc' : c = x'
      · subst hc'
        exact Or.inr ⟨by simp [hcu, hcx], hleaf⟩
      · refine Or.inl ⟨by simp [hcu, hcx, hc'], fun huc => ?_⟩
        by_contra hc
        rcases h c huc hc with e | e
        · exact hcx e
        · exact hc' e

/-- A ranked cover with a vertex of few exits. Let `T` be a tree on at least 3 vertices with a ranked
cover `(U, r)`, all ranks at most `ρ`. Suppose some `u ∈ U` has only one neighbour `x` outside `U`, or
exactly two, `x` and `x'`, where `x'` is a leaf of `T`. Then on every host with at least `2|T|`
vertices the `T`-process stops within `4 + ρ` rounds. -/
theorem lem_few_exits {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W) (hT : T.IsTree)
    (h3 : 3 ≤ Fintype.card W) (U : Finset W) (r : W → ℕ) (hU : IsRankedCover T U r) (ρ : ℕ)
    (hρ : ∀ u ∈ U, r u ≤ ρ) (u x : W) (hu : u ∈ U) (hx : x ∉ U) (hux : T.Adj u x)
    (hexit : (∀ y, T.Adj u y → y ∉ U → y = x) ∨
      ∃ x', x' ≠ x ∧ x' ∉ U ∧ T.Adj u x' ∧ (∀ c, T.Adj x' c → c = u) ∧
        ∀ y, T.Adj u y → y ∉ U → y = x ∨ y = x')
    (hn : 2 * Fintype.card W ≤ Fintype.card V) (G : SimpleGraph V) :
    FMS1.runningTime T G ≤ 4 + ρ := by
  classical
  refine runningTime_le_of_forall_ne fun hne => ?_
  have hpos : 0 < FMS1.runningTime T G := by
    by_contra h0
    have h0' : FMS1.runningTime T G = 0 := by omega
    have hmem := Nat.sInf_mem (FMS1.runningTime_set_nonempty T G)
    exact hne _ (by omega : FMS1.runningTime T G < 4 + ρ) hmem
  obtain ⟨φ, hφi, hφ⟩ := exists_copy_of_pos hpos
  -- time 1 + ρ
  have t1 : ∀ v ∈ U, ∀ w, w ∉ Set.range φ → (FMS1.hProcess T G (1 + ρ)).Adj (φ v) w :=
    fun v hv w hw => hProcess_monotone T G (Nat.add_le_add_left (hρ v hv) 1)
      ((lem_spread T U r hU ρ hρ G 1 φ hφi hφ).1 v hv w hw)
  -- time 2 + ρ
  have t2 : ∀ y y', y ∉ Set.range φ → y' ∉ Set.range φ → y ≠ y' →
      (FMS1.hProcess T G (1 + ρ + 1)).Adj y y' := by
    intro y y' hy hy' hyy
    rw [hProcess_succ]
    exact outside_clique_step hU.cover hφi
      (fun a b hab => hProcess_monotone T G (Nat.le_add_right 1 ρ) (hφ a b hab)) t1 hu hx hux
      hexit hy hy' hyy
  have hZ : ∀ z, z ∈ (Finset.univ.image φ)ᶜ ↔ z ∉ Set.range φ := by
    intro z
    simp
  have hcard : Fintype.card W ≤ ((Finset.univ.image φ)ᶜ).card := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ hφi, Finset.card_univ]
    omega
  -- time 3 + ρ
  have t3 : ∀ q p, q ∉ Set.range φ → p ∈ Set.range φ →
      (FMS1.hProcess T G (1 + ρ + 1 + 1)).Adj q p := by
    intro q p hq hp
    rw [hProcess_succ]
    refine hStep_adj_of_hub hT (by omega) (fun e => hq (e ▸ hp))
      ((Finset.univ.image φ)ᶜ.erase q) ?_ ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_erase, hZ] at hz
      exact t2 q z hq hz.2 hz.1.symm
    · intro h
      rw [Finset.mem_erase, hZ] at h
      exact h.2 hp
    · intro z hz z' hz' hzz
      rw [Finset.mem_erase, hZ] at hz hz'
      exact t2 z z' hz.2 hz'.2 hzz
    · rw [Finset.card_erase_of_mem ((hZ q).2 hq)]
      omega
  have hm' : FMS1.hProcess T G (1 + ρ + 1) ≤ FMS1.hProcess T G (1 + ρ + 1 + 1) :=
    hProcess_monotone T G (Nat.le_succ _)
  -- time 4 + ρ
  have t4 : ∀ p q, p ≠ q → (FMS1.hProcess T G (1 + ρ + 1 + 1 + 1)).Adj p q := by
    intro p q hpq
    have hs : FMS1.hProcess T G (1 + ρ + 1 + 1) ≤ FMS1.hProcess T G (1 + ρ + 1 + 1 + 1) :=
      hProcess_monotone T G (Nat.le_succ _)
    by_cases hp : p ∈ Set.range φ
    · by_cases hq : q ∈ Set.range φ
      · rw [hProcess_succ]
        refine hStep_adj_of_hub hT (by omega) hpq (Finset.univ.image φ)ᶜ ?_ ?_ ?_ (by omega)
        · intro z hz
          exact (t3 z p ((hZ z).1 hz) hp).symm
        · intro h
          exact (hZ q).1 h hq
        · intro z hz z' hz' hzz
          exact hm' (t2 z z' ((hZ z).1 hz) ((hZ z').1 hz') hzz)
      · exact hs (t3 q p hq hp).symm
    · by_cases hq : q ∈ Set.range φ
      · exact hs (t3 p q hp hq)
      · exact hs (hm' (t2 p q hp hq hpq))
  rw [show 4 + ρ = 1 + ρ + 1 + 1 + 1 by omega, eq_top_iff]
  intro p q hpq
  exact t4 p q hpq

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- The explicit cover of a caterpillar. Let the first and the last of the `k ≥ 2` spine vertices have a
leaf. The spine vertices with even distance back to the last hairy one, with `1 +` half of that
distance as rank, form a ranked cover of `Cat k l`. All ranks are at most `k / 2` (rounded down), and
at most `1 +` the number of cover vertices without a leaf. -/
theorem lem_cat_cover (k : ℕ) (l : ℕ → ℕ) (hk : 2 ≤ k) (h0 : 1 ≤ l 0) (h1 : 1 ≤ l (k - 1)) :
    IsRankedCover (Cat k l) (catCover k l) (catRank l) ∧
    ∀ u ∈ catCover k l, catRank l u ≤ k / 2 ∧ catRank l u ≤ 1 + baldCount k l := by
  have hlast : gap l (k - 1) = 0 := gap_of_hairy h1
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro a b hab
    simp only [Finset.mem_coe]
    have key : ∀ i j : Fin k, i.val + 1 = j.val → Even (gap l i) ∨ Even (gap l j) := by
      intro i j h
      rw [← h]
      by_cases h0 : l (i.val + 1) = 0
      · rw [gap_succ_of_bald h0, Nat.even_iff, Nat.even_iff]
        omega
      · right
        rw [gap_of_hairy (by omega)]
        exact Even.zero
    have leaf : ∀ x : (Σ i : Fin k, Fin (l i)), Even (gap l x.1) := by
      intro x
      have := x.2.isLt
      rw [gap_of_hairy (by omega)]
      exact Even.zero
    rcases a with i | x <;> rcases b with j | y
    · rw [inl_mem_catCover, inl_mem_catCover]
      rcases (cat_adj_spine i j).1 hab with h | h
      · exact key i j h
      · exact (key j i h).symm
    · left
      rw [inl_mem_catCover, ← (cat_adj_leaf i y).1 hab]
      exact leaf y
    · right
      rw [inl_mem_catCover, ← (cat_leaf_adj j x).1 hab]
      exact leaf x
    · exact absurd hab (cat_leaf_leaf x y)
  · rintro (i | x) hu
    · exact Nat.le_add_right 1 _
    · exact absurd hu (inr_notMem_catCover x)
  · rintro (i | x) hu
    · rw [inl_mem_catCover, Nat.even_iff] at hu
      by_cases hg : gap l i = 0
      · have hl : 1 ≤ l i := by
          rcases i with ⟨i, hi⟩
          cases i with
          | zero => exact h0
          | succ i =>
            by_contra hc
            have := gap_succ_of_bald (l := l) (i := i) (by simp only at hc; omega)
            simp only at hg
            omega
        refine ⟨.inr ⟨i, ⟨0, hl⟩⟩, inr_notMem_catCover _, (cat_adj_leaf _ _).2 rfl, ?_⟩
        rintro (c | c) hc hne
        · exact absurd (congrArg Sum.inl ((cat_leaf_adj _ _).1 hc).symm) hne
        · exact absurd hc (cat_leaf_leaf _ _)
      · obtain ⟨j, hj, -, hgj⟩ := gap_pos (l := l) (i := i) (by omega)
        obtain ⟨m, hm, hlj, hgm⟩ := gap_pos (l := l) (i := j) (by omega)
        have hi := i.isLt
        refine ⟨.inl ⟨j, by omega⟩, ?_, (cat_adj_spine _ _).2 (Or.inr hj.symm), ?_⟩
        · rw [inl_mem_catCover, Nat.even_iff]
          simp only
          omega
        · rintro (c | c) hc hne
          · have hcm : c.val = m := by
              rcases (cat_adj_spine _ _).1 hc with h | h
              · exact absurd (congrArg Sum.inl (Fin.ext (by simp only at h; omega))) hne
              · simp only at h
                omega
            change 1 + gap l c / 2 < 1 + gap l i / 2
            rw [hcm]
            omega
          · have h := (cat_adj_leaf _ _).1 hc
            have h2 : 1 ≤ l c.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) c.2.isLt
            rw [h] at h2
            simp only at h2
            omega
    · exact absurd hu (inr_notMem_catCover x)
  · rintro (i | x) hu
    · have hb := half_gap_le_baldCount (l := l) i
      have hle := gap_le l i
      have hi := i.isLt
      change 1 + gap l i / 2 ≤ k / 2 ∧ 1 + gap l i / 2 ≤ 1 + baldCount k l
      refine ⟨?_, by omega⟩
      by_cases h : i.val = k - 1
      · rw [h, hlast]
        omega
      · omega
    · exact absurd hu (inr_notMem_catCover x)

end EveryCaterpillar

end

section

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

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- Two entries are neighbours in the list `0, ..., a-1`, in this order, when they are consecutive
numbers. -/
theorem pair_infix_finRange {a : ℕ} (u v : Fin a) :
    [u, v] <:+: List.finRange a ↔ u.val + 1 = v.val := by
  constructor
  · rintro ⟨s, t, h⟩
    have h1 : (List.finRange a)[s.length]? = some u := by rw [← h]; simp
    have h2 : (List.finRange a)[s.length + 1]? = some v := by rw [← h]; simp
    obtain ⟨_, h1⟩ := List.getElem?_eq_some_iff.1 h1
    obtain ⟨_, h2⟩ := List.getElem?_eq_some_iff.1 h2
    rw [← h1, ← h2]
    simp
  · intro h
    have hu : u.val < (List.finRange a).length := by simp
    have hv : v.val < (List.finRange a).length := by simp
    have e1 := List.drop_eq_getElem_cons hu
    have e2 := List.drop_eq_getElem_cons hv
    rw [List.getElem_finRange] at e1 e2
    refine ⟨(List.finRange a).take u.val, (List.finRange a).drop (v.val + 1), ?_⟩
    calc (List.finRange a).take u.val ++ [u, v] ++ (List.finRange a).drop (v.val + 1)
        = (List.finRange a).take u.val ++ (u :: v :: (List.finRange a).drop (v.val + 1)) := by simp
      _ = (List.finRange a).take u.val ++ (List.finRange a).drop u.val := by
          rw [e1, h, e2]
          simp
      _ = List.finRange a := List.take_append_drop _ _

/-- The path graph on `a ≥ 1` vertices is the linear forest with the single list `0, ..., a-1`. -/
theorem isPathBlocks_pathGraph {a : ℕ} (ha : 1 ≤ a) :
    IsPathBlocks (pathGraph a) [List.finRange a] where
  nodup := by simpa using List.nodup_finRange a
  mem v := by simp
  ne_nil l hl := by
    obtain rfl := List.mem_singleton.1 hl
    intro h
    have := congrArg List.length h
    simp at this
    omega
  adj_iff u v := by
    simp [Consec, pair_infix_finRange, pathGraph_adj]

end EveryCaterpillar

end

section

namespace EveryCaterpillar

/-- A list without repetition whose entries are pairwise adjacent is a chain, in any order. -/
theorem isChain_of_clique {S : Type*} {r : S → S → Prop} {l : List S} (hn : l.Nodup)
    (h : ∀ u ∈ l, ∀ v ∈ l, u ≠ v → r u v) : l.IsChain r := by
  refine List.Pairwise.isChain ?_
  exact hn.imp_of_mem fun {a b} ha hb hab => h a ha b hb hab

/-- An entry of a list can be moved to the front. -/
theorem exists_perm_cons {S : Type*} {x : S} {l : List S} (h : x ∈ l) : ∃ m, l.Perm (x :: m) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨s ++ t, List.perm_middle⟩

/-- Two different entries of a list can be moved to the front. -/
theorem exists_perm_cons_cons {S : Type*} {x y : S} {l : List S} (hx : x ∈ l) (hy : y ∈ l)
    (h : x ≠ y) : ∃ m, l.Perm (x :: y :: m) := by
  obtain ⟨m, hm⟩ := exists_perm_cons hx
  have hy' : y ∈ m := (List.mem_cons.1 (hm.mem_iff.1 hy)).resolve_left h.symm
  obtain ⟨n, hn⟩ := exists_perm_cons hy'
  exact ⟨n, hm.trans (hn.cons x)⟩

/-- Cutting (L8.1): a chain with `a * m` entries is cut into chains with `a` entries each. -/
theorem exists_cut {S : Type*} {r : S → S → Prop} (a : ℕ) : ∀ (m : ℕ) (l : List S),
    l.length = a * m → l.IsChain r →
      ∃ Q : List (List S), Q.flatten = l ∧ ∀ q ∈ Q, q.length = a ∧ q.IsChain r := by
  intro m
  induction m with
  | zero =>
    intro l hl _
    exact ⟨[], by simpa using (List.length_eq_zero_iff.1 (by simpa using hl)).symm, by simp⟩
  | succ m ih =>
    intro l hl hc
    rw [Nat.mul_succ] at hl
    obtain ⟨Q, h1, h2⟩ := ih (l.drop a) (by rw [List.length_drop]; omega)
      (hc.infix (List.drop_suffix a l).isInfix)
    refine ⟨l.take a :: Q, by rw [List.flatten_cons, h1, List.take_append_drop], ?_⟩
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨by rw [List.length_take]; omega, hc.infix (List.take_prefix a l).isInfix⟩
    · exact h2 q hq

/-- Cutting several chains at once: if all lengths are multiples of `a`, the chains are cut into
chains with `a` entries each. -/
theorem exists_cut_all {S : Type*} {r : S → S → Prop} (a : ℕ) : ∀ (L : List (List S)),
    (∀ l ∈ L, a ∣ l.length ∧ l.IsChain r) →
      ∃ Q : List (List S), Q.flatten = L.flatten ∧ ∀ q ∈ Q, q.length = a ∧ q.IsChain r := by
  intro L
  induction L with
  | nil => exact fun _ => ⟨[], rfl, by simp⟩
  | cons l L ih =>
    intro h
    obtain ⟨⟨m, hm⟩, hc⟩ := h l (by simp)
    obtain ⟨Q1, h1, h2⟩ := exists_cut a m l hm hc
    obtain ⟨Q2, h3, h4⟩ := ih fun k hk => h k (by simp [hk])
    refine ⟨Q1 ++ Q2, by simp [h1, h3], fun q hq => ?_⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact h2 q hq
    · exact h4 q hq

/-- Two chains are joined at an edge. -/
theorem isChain_join {S : Type*} {r : S → S → Prop} {l l' : List S} {x y : S}
    (h1 : (l ++ [x]).IsChain r) (h2 : r x y) (h3 : (y :: l').IsChain r) :
    (l ++ x :: y :: l').IsChain r :=
  List.isChain_append_cons_cons.2 ⟨h1, h2, h3⟩

/-- In a linear forest that is a subgraph of `H`, the listed paths are chains in `H`. -/
theorem IsPathBlocks.isChain {S : Type*} {F H : SimpleGraph S} {P : List (List S)}
    (hP : IsPathBlocks F P) (hH : F ≤ H) : ∀ l ∈ P, l.IsChain H.Adj := by
  intro l hl
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  rintro u v l1 l2 rfl
  exact hH ((hP.adj_iff u v).2 ⟨_, hl, Or.inl ⟨l1, l2, by simp⟩⟩)

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

variable {V W : Type*} [Fintype V]

/-- An explicit copy of `T` in `G + xy` that uses the pair `xy` makes `x` and `y` adjacent after
one round. Here `xy` may already be an edge of `G`. -/
theorem hStep_adj_of_copy (T : SimpleGraph W) (G : SimpleGraph V) {x y : V} (f : W → V)
    (hf : Function.Injective f)
    (hadj : ∀ a b, T.Adj a b → G.Adj (f a) (f b) ∨ (f a = x ∧ f b = y) ∨ (f a = y ∧ f b = x))
    (he : ∃ a b, T.Adj a b ∧ f a = x ∧ f b = y) : (FMS1.hStep T G).Adj x y := by
  by_cases hG : G.Adj x y
  · exact le_hStep T G hG
  · refine (hStep_adj_iff T G ?_ hG).2 ⟨f, hf, hadj, he⟩
    obtain ⟨a, b, hab, rfl, rfl⟩ := he
    exact hf.ne hab.ne

end EveryCaterpillar

end

section

namespace EveryCaterpillar

/-- A rearrangement of the values of `f` along a list lifts to a rearrangement of the list. -/
theorem exists_perm_of_map_perm {α β : Type*} (f : α → β) {l₁ l₂ : List β} (h : l₁.Perm l₂) :
    ∀ Q : List α, Q.map f = l₁ → ∃ Q' : List α, Q.Perm Q' ∧ Q'.map f = l₂ := by
  induction h with
  | nil => exact fun Q hQ => ⟨Q, .refl _, hQ⟩
  | cons x _ ih =>
    intro Q hQ
    obtain ⟨a, Q, rfl, rfl, h⟩ := List.map_eq_cons_iff.1 hQ
    obtain ⟨Q', h1, h2⟩ := ih Q h
    exact ⟨a :: Q', h1.cons a, by simp [h2]⟩
  | swap x y l =>
    intro Q hQ
    obtain ⟨a, Q, rfl, rfl, h⟩ := List.map_eq_cons_iff.1 hQ
    obtain ⟨b, Q, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 h
    exact ⟨b :: a :: Q, List.Perm.swap _ _ _, by simp⟩
  | trans _ _ ih1 ih2 =>
    intro Q hQ
    obtain ⟨Q', h1, h2⟩ := ih1 Q hQ
    obtain ⟨Q'', h3, h4⟩ := ih2 Q' h2
    exact ⟨Q'', h1.trans h3, h4⟩

/-- A list without repetition can be mapped entry by entry to any list of the same length. -/
theorem exists_map_eq {α β : Type*} (d : β) : ∀ (l : List α) (l' : List β), l.Nodup →
    l.length = l'.length → ∃ f : α → β, l.map f = l' := by
  classical
  intro l
  induction l with
  | nil =>
    intro l' _ h
    exact ⟨fun _ => d, by simpa using (List.length_eq_zero_iff.1 h.symm).symm⟩
  | cons a l ih =>
    intro l' hn h
    cases l' with
    | nil => simp at h
    | cons b l' =>
      obtain ⟨f, hf⟩ := ih l' (List.nodup_cons.1 hn).2 (by simpa using h)
      refine ⟨Function.update f a b, ?_⟩
      rw [List.map_cons, Function.update_self, ← hf]
      congr 1
      refine List.map_congr_left fun c hc => Function.update_of_ne ?_ _ _
      rintro rfl
      exact (List.nodup_cons.1 hn).1 hc

/-- Two lists of lists with the same lengths: the first is mapped to the second by one map. -/
theorem exists_map_map_eq {α β : Type*} (d : β) (P : List (List α)) (Q : List (List β))
    (hn : P.flatten.Nodup) (h : Q.map List.length = P.map List.length) :
    ∃ f : α → β, P.map (List.map f) = Q := by
  obtain ⟨f, hf⟩ := exists_map_eq d P.flatten Q.flatten hn (by
    rw [List.length_flatten, List.length_flatten, h])
  refine ⟨f, List.eq_iff_flatten_eq.2 ⟨by rw [← hf, List.map_flatten], ?_⟩⟩
  rw [h, List.map_map]
  exact List.map_congr_left fun l _ => by simp

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- How a new pair is found for a linear forest. Let `F` be the disjoint union of the paths listed in
`P`. Suppose vertices of the host are arranged, without repetition, in lists `Q` with the same lengths
as those of `P` (in any order), such that any two consecutive entries of a list are adjacent in `H` or
are the pair `xy`, and `x`, `y` are consecutive in one of the lists. Then `x` and `y` are adjacent
after one round of the `F`-process from `H`. The host may have more vertices than `F`. -/
theorem lem_forest_step {V S : Type*} [Fintype V] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (H : SimpleGraph V) (x y : V) (Q : List (List V))
    (hlen : (Q.map List.length).Perm (P.map List.length)) (hnodup : Q.flatten.Nodup)
    (hchain : ∀ l ∈ Q, l.IsChain fun u v => H.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x))
    (hxy : ∃ l ∈ Q, Consec l x y) : (FMS1.hStep F H).Adj x y := by
  obtain ⟨Q', hQ, hQ'⟩ := exists_perm_of_map_perm List.length hlen Q rfl
  obtain ⟨f, rfl⟩ := exists_map_map_eq x P Q' hP.nodup hQ'
  have hn : (P.flatten.map f).Nodup := by
    rw [List.map_flatten]
    exact hQ.flatten.nodup_iff.1 hnodup
  have hpair : ∀ l ∈ P, ∀ a b, [a, b] <:+: l →
      H.Adj (f a) (f b) ∨ (f a = x ∧ f b = y) ∨ (f a = y ∧ f b = x) := by
    intro l hl a b hab
    have h1 := (hchain (l.map f) (hQ.mem_iff.2 (List.mem_map_of_mem hl))).infix (hab.map f)
    simpa using h1
  have hback : ∀ (l : List S) (u v : V), [u, v] <:+: l.map f →
      ∃ a b, [a, b] <:+: l ∧ f a = u ∧ f b = v := by
    rintro l u v ⟨s, t, h⟩
    obtain ⟨l1, l2, rfl, h1, -⟩ := List.map_eq_append_iff.1 h.symm
    obtain ⟨l3, l4, rfl, -, h2⟩ := List.map_eq_append_iff.1 h1
    obtain ⟨a, l5, rfl, ha, h3⟩ := List.map_eq_cons_iff.1 h2
    obtain ⟨b, l6, rfl, hb, h4⟩ := List.map_eq_cons_iff.1 h3
    obtain rfl := List.map_eq_nil_iff.1 h4
    exact ⟨a, b, ⟨l3, l2, rfl⟩, ha, hb⟩
  refine hStep_adj_of_copy F H f
    (fun a b hab => List.inj_on_of_nodup_map hn (hP.mem a) (hP.mem b) hab) ?_ ?_
  · intro a b hab
    obtain ⟨l, hl, h | h⟩ := (hP.adj_iff a b).1 hab
    · exact hpair l hl a b h
    · rcases hpair l hl b a h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · obtain ⟨l, hl, h⟩ := hxy
    obtain ⟨l, hlP, rfl⟩ := List.mem_map.1 (hQ.mem_iff.1 hl)
    rcases h with h | h
    · obtain ⟨a, b, hab, ha, hb⟩ := hback l x y h
      exact ⟨a, b, (hP.adj_iff a b).2 ⟨l, hlP, Or.inl hab⟩, ha, hb⟩
    · obtain ⟨b, a, hab, hb, ha⟩ := hback l y x h
      exact ⟨a, b, (hP.adj_iff a b).2 ⟨l, hlP, Or.inr hab⟩, ha, hb⟩

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- One list `l` of a copy of the forest is rearranged to `l'`, all other lists are kept: if the
consecutive pairs of `l'` are edges or the pair `xy`, and `xy` is one of them, then `x` and `y` are
adjacent after one round. -/
theorem hStep_adj_of_rearrange {V S : Type*} [Fintype V] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (H : SimpleGraph V) (Q : List (List V))
    (hlen : (Q.map List.length).Perm (P.map List.length)) (hnodup : Q.flatten.Nodup)
    (hchain : ∀ l ∈ Q, l.IsChain H.Adj) (l l' : List V) (hl : l ∈ Q) (hp : l.Perm l') (x y : V)
    (hc : l'.IsChain fun u v => H.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x))
    (hxy : Consec l' x y) : (FMS1.hStep F H).Adj x y := by
  obtain ⟨Q1, Q2, rfl⟩ := List.append_of_mem hl
  refine lem_forest_step F P hP H x y (Q1 ++ l' :: Q2) ?_ ?_ ?_ ⟨l', by simp, hxy⟩
  · simpa [hp.length_eq] using hlen
  · have h : (Q1 ++ l :: Q2).flatten.Perm (Q1 ++ l' :: Q2).flatten := by
      simp only [List.flatten_append, List.flatten_cons]
      exact (hp.append_right _).append_left _
    exact h.nodup_iff.1 hnodup
  · intro m hm
    rcases List.mem_append.1 hm with h | h
    · exact (hchain m (by simp [h])).imp fun _ _ => Or.inl
    · rcases List.mem_cons.1 h with rfl | h
      · exact hc
      · exact (hchain m (by simp [h])).imp fun _ _ => Or.inl

/-- The first entry of a path that covers one list is adjacent to all others after one round. -/
theorem hStep_adj_head {V S : Type*} [Fintype V] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (H : SimpleGraph V) (Q : List (List V))
    (hlen : (Q.map List.length).Perm (P.map List.length)) (hnodup : Q.flatten.Nodup)
    (hchain : ∀ l ∈ Q, l.IsChain H.Adj) (l : List V) (hl : l ∈ Q) (u : V) (T : List V)
    (hp : l.Perm (u :: T)) (hc : (u :: T).IsChain H.Adj) (v : V) (hv : v ∈ T) :
    (FMS1.hStep F H).Adj u v := by
  obtain ⟨A, C, rfl⟩ := List.append_of_mem hv
  rw [← List.cons_append] at hc hp
  obtain ⟨h1, h2, -⟩ := List.isChain_append.1 hc
  refine hStep_adj_of_rearrange F P hP H Q hlen hnodup hchain l ((u :: A).reverse ++ v :: C) hl
    (hp.trans ((List.reverse_perm _).symm.append_right _)) u v ?_
    (Or.inl ⟨A.reverse, C, by simp⟩)
  refine List.isChain_append.2 ⟨?_, h2.imp fun _ _ => Or.inl, ?_⟩
  · exact List.isChain_reverse.2 (h1.imp fun _ _ h => Or.inl h.symm)
  · simp

/-- If the first entry `p` and the last entry `q` of a list of the copy are adjacent to all others,
then any two inner entries `u`, `v`, in this order, are adjacent after one round. -/
theorem hStep_adj_inner {V S : Type*} [Fintype V] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (H : SimpleGraph V) (Q : List (List V))
    (hlen : (Q.map List.length).Perm (P.map List.length)) (hnodup : Q.flatten.Nodup)
    (hchain : ∀ l ∈ Q, l.IsChain H.Adj) (p q u v : V) (A B C : List V)
    (hl : (p :: A) ++ (u :: B) ++ (v :: C) ++ [q] ∈ Q)
    (h1 : ∀ w ∈ A ++ B ++ [q], H.Adj p w) (h2 : ∀ w ∈ A ++ B ++ C ++ [v], H.Adj q w) :
    (FMS1.hStep F H).Adj u v := by
  have hc := hchain _ hl
  obtain ⟨h3, -, -⟩ := List.isChain_append.1 hc
  obtain ⟨h4, hvC, -⟩ := List.isChain_append.1 h3
  obtain ⟨hpA, huB, -⟩ := List.isChain_append.1 h4
  have hA : A.IsChain H.Adj := hpA.tail
  have hB : B.IsChain H.Adj := huB.tail
  -- the new order: A, p, B, q, C reversed, v, u
  refine hStep_adj_of_rearrange F P hP H Q hlen hnodup hchain _
    (A ++ (p :: (B ++ (q :: ((v :: C).reverse ++ [u]))))) hl ?_ u v ?_
    (Or.inr ⟨A ++ (p :: (B ++ (q :: C.reverse))), [], by simp⟩)
  · classical
    rw [List.perm_iff_count]
    intro a
    simp only [List.count_append, List.count_cons, List.count_reverse, List.count_nil]
    omega
  · have e1 : ((v :: C).reverse ++ [u]).IsChain
        fun a b => H.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
      refine List.isChain_append.2 ⟨List.isChain_reverse.2 (hvC.imp fun _ _ h => Or.inl h.symm),
        by simp, by simp⟩
    have e2 : (q :: ((v :: C).reverse ++ [u])).IsChain
        fun a b => H.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
      refine List.isChain_cons.2 ⟨fun w hw => Or.inl (h2 w ?_), e1⟩
      rw [List.head?_append_of_ne_nil _ (by simp)] at hw
      have := List.mem_of_mem_head? hw
      simp only [List.mem_reverse, List.mem_cons] at this
      simp only [List.mem_append, List.mem_singleton]
      tauto
    have e3 : (B ++ (q :: ((v :: C).reverse ++ [u]))).IsChain
        fun a b => H.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
      refine List.isChain_append.2 ⟨hB.imp fun _ _ => Or.inl, e2, fun a ha b hb => ?_⟩
      obtain rfl : q = b := by simpa using hb
      exact Or.inl (h2 a (by simp [List.mem_of_mem_getLast? ha])).symm
    refine List.isChain_append.2 ⟨hA.imp fun _ _ => Or.inl,
      List.isChain_cons.2 ⟨fun w hw => Or.inl (h1 w ?_), e3⟩, fun a ha b hb => ?_⟩
    · cases B with
      | nil => simp_all
      | cons b B => simp_all
    · obtain rfl : p = b := by simpa using hb
      exact Or.inl (h1 a (by simp [List.mem_of_mem_getLast? ha])).symm

/-- Two rounds fill the paths of a linear forest. Let `F` be the disjoint union of the paths listed in
`P`, and let `Q` be the vertex lists of a copy of `F` in `H`: lists without repetition, of the same
lengths as those of `P`, with consecutive entries adjacent in `H`. For a list `l` of `Q`:

* after one round the first and the last entry of `l` are adjacent to all other entries of `l`;
* after two rounds any two entries of `l` are adjacent. -/
theorem lem_forest_blocks {V S : Type*} [Fintype V] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (H : SimpleGraph V) (Q : List (List V))
    (hlen : (Q.map List.length).Perm (P.map List.length)) (hnodup : Q.flatten.Nodup)
    (hchain : ∀ l ∈ Q, l.IsChain H.Adj) (l : List V) (hl : l ∈ Q) :
    (∀ u ∈ l, ∀ v ∈ l, u ≠ v → (l.head? = some u ∨ l.getLast? = some u) →
      (FMS1.hProcess F H 1).Adj u v) ∧
    ∀ u ∈ l, ∀ v ∈ l, u ≠ v → (FMS1.hProcess F H 2).Adj u v := by
  have hfirst : ∀ u ∈ l, ∀ v ∈ l, u ≠ v → (l.head? = some u ∨ l.getLast? = some u) →
      (FMS1.hProcess F H 1).Adj u v := by
    intro u _ v hv huv h
    rw [hProcess_succ]
    show (FMS1.hStep F H).Adj u v
    rcases h with h | h
    · obtain ⟨T, rfl⟩ := List.head?_eq_some_iff.1 h
      exact hStep_adj_head F P hP H Q hlen hnodup hchain _ hl u T (.refl _) (hchain _ hl) v
        ((List.mem_cons.1 hv).resolve_left huv.symm)
    · obtain ⟨T, rfl⟩ := List.getLast?_eq_some_iff.1 h
      have hr : (T ++ [u]).reverse = u :: T.reverse := by simp
      refine hStep_adj_head F P hP H Q hlen hnodup hchain _ hl u T.reverse
        (hr ▸ (List.reverse_perm _).symm) ?_ v ?_
      · rw [← hr]
        exact List.isChain_reverse.2 ((hchain _ hl).imp fun _ _ h => h.symm)
      · simpa [huv.symm] using hv
  refine ⟨hfirst, ?_⟩
  have hup : ∀ {a b}, (FMS1.hProcess F H 1).Adj a b → (FMS1.hProcess F H 2).Adj a b :=
    fun h => hProcess_monotone F H (by norm_num : 1 ≤ 2) h
  have hchain1 : ∀ m ∈ Q, m.IsChain (FMS1.hProcess F H 1).Adj := fun m hm =>
    (hchain m hm).imp fun _ _ h => hProcess_monotone F H (Nat.zero_le 1) h
  have hln : l.Nodup := (List.nodup_flatten.1 hnodup).1 l hl
  -- `u` before `v`
  have key : ∀ u v (A B C : List V), l = A ++ u :: (B ++ v :: C) →
      (FMS1.hProcess F H 2).Adj u v := by
    intro u v A B C h
    have huv : u ≠ v := by
      rintro rfl
      rw [h] at hln
      simp [List.nodup_append] at hln
    have hu : u ∈ l := by simp [h]
    have hv : v ∈ l := by simp [h]
    rcases A with _ | ⟨p, A⟩
    · exact hup (hfirst u hu v hv huv (Or.inl (by simp [h])))
    rcases List.eq_nil_or_concat C with rfl | ⟨C, q, rfl⟩
    · exact hup (hfirst v hv u hu huv.symm (Or.inr
        (List.getLast?_eq_some_iff.2 ⟨p :: A ++ u :: B, by simp [h]⟩))).symm
    have h' : l = (p :: A) ++ (u :: B) ++ (v :: C) ++ [q] := by simp [h]
    subst h'
    rw [hProcess_succ]
    refine hStep_adj_inner F P hP _ Q hlen hnodup hchain1 p q u v A B C hl ?_ ?_
    · intro w hw
      refine hfirst p (by simp) w ?_ ?_ (Or.inl (by simp))
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hw ⊢
        tauto
      · rintro rfl
        clear h hfirst hchain hchain1 hl hnodup hlen
        simp only [List.mem_append, List.mem_singleton] at hw
        simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons] at hln
        tauto
    · intro w hw
      refine hfirst q (by simp) w ?_ ?_ (Or.inr (List.getLast?_eq_some_iff.2 ⟨_, rfl⟩))
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hw ⊢
        tauto
      · rintro rfl
        clear h hfirst hchain hchain1 hl hnodup hlen
        have := (List.nodup_append.1 hln).2.2
        simp only [List.mem_append, List.mem_singleton] at hw
        refine this q ?_ q (by simp) rfl
        simp only [List.mem_append, List.mem_cons]
        tauto
  intro u hu v hv huv
  obtain ⟨A, C, h⟩ := List.append_of_mem hu
  have hv' : v ∈ A ∨ v ∈ C := by
    rw [h] at hv
    simpa [huv.symm] using hv
  rcases hv' with hv' | hv'
  · obtain ⟨A1, A2, rfl⟩ := List.append_of_mem hv'
    exact (key v u A1 A2 C (by simp [h])).symm
  · obtain ⟨C1, C2, rfl⟩ := List.append_of_mem hv'
    exact key u v A C1 C2 h

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- A sequence of at least `a` different vertices whose consecutive pairs are edges, except possibly the
first pair `xy`: after one round of the process of `P_a` the pair `xy` is an edge. -/
theorem path_step {V : Type*} [Fintype V] {a : ℕ} (ha : 2 ≤ a) (K : SimpleGraph V) {x y : V}
    {T : List V} (hlen : a ≤ T.length + 2) (hn : (x :: y :: T).Nodup)
    (hc : (y :: T).IsChain K.Adj) : (FMS1.hStep (pathGraph a) K).Adj x y := by
  have hp : (x :: y :: T.take (a - 2)) <+: (x :: y :: T) := by
    simpa using List.take_prefix (a - 2) T
  have hp' : (y :: T.take (a - 2)) <+: (y :: T) := by
    simpa using List.take_prefix (a - 2) T
  refine lem_forest_step (pathGraph a) _ (isPathBlocks_pathGraph (by omega)) K x y
    [x :: y :: T.take (a - 2)] ?_ ?_ ?_ ⟨_, List.mem_singleton.2 rfl, Or.inl ⟨[], T.take (a - 2), rfl⟩⟩
  · have e : (x :: y :: T.take (a - 2)).length = a := by
      simp only [List.length_cons, List.length_take]
      omega
    simp only [List.map_cons, List.map_nil, e, List.length_finRange]
    exact .refl _
  · simpa using hn.sublist hp.sublist
  · intro l hl
    obtain rfl := List.mem_singleton.1 hl
    exact List.isChain_cons_cons.2 ⟨Or.inr (Or.inl ⟨rfl, rfl⟩),
      (hc.infix hp'.isInfix).imp fun _ _ => Or.inl⟩

/-- If the host contains a path on `a ≥ 3` vertices, the process of `P_a` is complete after two
rounds. -/
theorem path_two_rounds {V : Type*} [Fintype V] {a : ℕ} (ha : 3 ≤ a) (H : SimpleGraph V)
    (l : List V) (hla : l.length = a) (hn : l.Nodup) (hc : l.IsChain H.Adj) :
    FMS1.hProcess (pathGraph a) H 2 = ⊤ := by
  have e1 : FMS1.hProcess (pathGraph a) H 1 = FMS1.hStep (pathGraph a) H :=
    hProcess_succ _ H 0
  obtain ⟨hb1, hb2⟩ := lem_forest_blocks (pathGraph a) _ (isPathBlocks_pathGraph (by omega)) H [l]
    (by simp [hla]) (by simpa using hn) (by simpa using hc) l (by simp)
  have hup : ∀ {u v}, (FMS1.hProcess (pathGraph a) H 1).Adj u v →
      (FMS1.hProcess (pathGraph a) H 2).Adj u v :=
    fun h => hProcess_monotone _ H (by norm_num : 1 ≤ 2) h
  have hc1 : l.IsChain (FMS1.hProcess (pathGraph a) H 1).Adj :=
    hc.imp fun _ _ h => hProcess_monotone _ H (Nat.zero_le 1) h
  -- the ends are joined to everything outside after one round
  have hfirst : ∀ (p : V) (T : List V), (p :: T).length = a → (p :: T).Nodup →
      (p :: T).IsChain H.Adj → ∀ w, w ∉ p :: T → (FMS1.hProcess (pathGraph a) H 1).Adj w p := by
    intro p T h1 h2 h3 w hw
    rw [e1]
    exact path_step (by omega) H (by simp at h1; omega) (List.nodup_cons.2 ⟨hw, h2⟩) h3
  have hlast : ∀ (q : V) (T : List V), l = T ++ [q] → ∀ w, w ∉ l →
      (FMS1.hProcess (pathGraph a) H 1).Adj w q := by
    intro q T h w hw
    have hr : l.reverse = q :: T.reverse := by simp [h]
    refine hfirst q T.reverse ?_ ?_ ?_ w ?_
    · rw [← hr, List.length_reverse, hla]
    · rw [← hr]; exact List.nodup_reverse.2 hn
    · rw [← hr]; exact List.isChain_reverse.2 (hc.imp fun _ _ h => h.symm)
    · rw [← hr]; simpa using hw
  -- one vertex on the path, one outside
  have hmix : ∀ x ∈ l, ∀ y, y ∉ l → (FMS1.hProcess (pathGraph a) H 2).Adj y x := by
    intro x hx y hy
    obtain ⟨A, B, h⟩ := List.append_of_mem hx
    rcases A with _ | ⟨p, A⟩
    · rw [List.nil_append] at h
      exact hup (hfirst x B (h ▸ hla) (h ▸ hn) (h ▸ hc) y (h ▸ hy))
    rcases List.eq_nil_or_concat B with rfl | ⟨B, q, rfl⟩
    · exact hup (hlast x (p :: A) h y hy)
    have h' : l = (p :: (A ++ [x])) ++ (B ++ [q]) := by simp [h]
    have hpq : (FMS1.hProcess (pathGraph a) H 1).Adj p q := by
      refine hb1 p (by simp [h]) q (by simp [h]) ?_ (Or.inl (by simp [h]))
      rintro rfl
      rw [h] at hn
      simp at hn
    rw [h'] at hc1
    obtain ⟨c1, c2, -⟩ := List.isChain_append.1 hc1
    have hperm : (x :: (A.reverse ++ p :: q :: B.reverse)).Perm l := by
      classical
      rw [h, List.perm_iff_count]
      intro b
      simp only [List.count_append, List.count_cons, List.count_reverse, List.count_nil,
        List.concat_eq_append]
      omega
    rw [hProcess_succ]
    refine path_step (by omega) _ (T := A.reverse ++ p :: q :: B.reverse) ?_ ?_ ?_
    · have := hperm.length_eq
      simp only [List.length_cons] at this
      omega
    · exact List.nodup_cons.2 ⟨fun hm => hy (hperm.mem_iff.1 hm), hperm.nodup_iff.2 hn⟩
    · have c1' := List.isChain_reverse.2 (c1.imp fun _ _ h => h.symm)
      have c2' := List.isChain_reverse.2 (c2.imp fun _ _ h => h.symm)
      have := isChain_join (l := x :: A.reverse) (l' := B.reverse) (x := p) (y := q)
        (by simpa using c1') hpq (by simpa using c2')
      simpa using this
  refine eq_top_iff.2 fun x y hxy => ?_
  have hxy : x ≠ y := hxy
  by_cases hx : x ∈ l <;> by_cases hy : y ∈ l
  · exact hb2 x hx y hy hxy
  · exact (hmix x hx y hy).symm
  · exact hmix y hy x hx
  · obtain ⟨p, T, rfl⟩ := List.exists_cons_of_ne_nil (l := l) (by rintro rfl; simp at hla; omega)
    rw [hProcess_succ]
    refine path_step (by omega) _ (T := p :: T) (by omega) ?_ ?_
    · exact List.nodup_cons.2 ⟨by simpa [hxy] using hx, List.nodup_cons.2 ⟨hy, hn⟩⟩
    · exact List.isChain_cons_cons.2 ⟨hfirst p T hla hn hc y hy, hc1⟩

/-- Paths. For `a ≥ 3` the process of the path `P_a` on `a` vertices stops within 3 rounds on every host
graph. -/
theorem lem_path {V : Type*} [Fintype V] (a : ℕ) (ha : 3 ≤ a) (G : SimpleGraph V) :
    FMS1.runningTime (pathGraph a) G ≤ 3 := by
  rcases Nat.eq_zero_or_pos (FMS1.runningTime (pathGraph a) G) with h | h
  · omega
  obtain ⟨φ, hinj, hφ⟩ := exists_copy_of_pos h
  have key := path_two_rounds ha (FMS1.hProcess (pathGraph a) G 1) ((List.finRange a).map φ)
    (by simp) ((List.nodup_finRange a).map hinj) ?_
  · refine runningTime_le_of_eq_top ?_
    rw [hProcess_succ, hProcess_succ] at key ⊢
    exact key
  · rw [List.isChain_map]
    exact ((isPathBlocks_pathGraph (by omega)).isChain le_rfl _ (by simp)).imp
      fun u v huv => hφ u v huv

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- The caterpillar has `k + l 0 + ... + l (k-1)` vertices. -/
theorem card_catVert (k : ℕ) (l : ℕ → ℕ) :
    Fintype.card (CatVert k l) = k + ∑ i : Fin k, l i := by
  simp [CatVert]

/-- The edges of `S(1,2)`, in terms of the numbers of the vertices. -/
theorem s12_adj_iff_val (a b : Fin 5) : S12.Adj a b ↔
    (a.val = 0 ∧ b.val = 1 ∨ a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 2 ∨ a.val = 2 ∧ b.val = 0) ∨
    (a.val = 1 ∧ 3 ≤ b.val ∨ 3 ≤ a.val ∧ b.val = 1) := by
  fin_cases a <;> fin_cases b <;> simp [S12]

/-- A map from the caterpillar to a graph with as many vertices is an isomorphism if it is injective and
keeps edges and non-edges. -/
theorem nonempty_iso_of_injective {A B : Type*} [Fintype A] [Fintype B] {G : SimpleGraph A}
    {H : SimpleGraph B} (f : A → B) (hf : Function.Injective f)
    (hc : Fintype.card A = Fintype.card B) (h : ∀ a b, H.Adj (f a) (f b) ↔ G.Adj a b) :
    Nonempty (G ≃g H) :=
  ⟨⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hc⟩),
    fun {a b} => h a b⟩⟩

/-- With one leaf at each end of the spine and no others, the caterpillar is a path. -/
theorem cat_iso_path (k : ℕ) (l : ℕ → ℕ) (hk : 2 ≤ k)
    (hl : ∀ i < k, l i = if i = 0 ∨ i = k - 1 then 1 else 0)
    (hc : Fintype.card (CatVert k l) = k + 2) : Nonempty (Cat k l ≃g pathGraph (k + 2)) := by
  have hleaf : ∀ (i : Fin k) (m : Fin (l i)), (i.val = 0 ∨ i.val = k - 1) ∧ m.val = 0 := by
    intro i m
    have h1 := hl i i.isLt
    have h2 := m.isLt
    split_ifs at h1 with h
    · exact ⟨h, by omega⟩
    · omega
  let f : CatVert k l → Fin (k + 2) := fun v => match v with
    | .inl i => ⟨i.val + 1, by omega⟩
    | .inr x => ⟨if x.1.val = 0 then 0 else k + 1, by split <;> omega⟩
  have vi : ∀ i : Fin k, (f (.inl i)).val = i.val + 1 ∧ i.val < k := fun i => ⟨rfl, i.isLt⟩
  have vl : ∀ (i : Fin k) (m : Fin (l i)), (i.val = 0 ∧ (f (.inr ⟨i, m⟩)).val = 0) ∨
      (i.val = k - 1 ∧ i.val ≠ 0 ∧ (f (.inr ⟨i, m⟩)).val = k + 1) := by
    intro i m
    by_cases h : i.val = 0
    · exact Or.inl ⟨h, if_pos h⟩
    · exact Or.inr ⟨(hleaf i m).1.resolve_left h, h, if_neg h⟩
  refine nonempty_iso_of_injective f ?_ (by simpa using hc) ?_
  · rintro (i | ⟨i, m⟩) (j | ⟨j, n⟩) h <;> have h := congrArg Fin.val h <;>
      simp only [f] at h
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · have := i.isLt
      split_ifs at h <;> omega
    · have := j.isLt
      split_ifs at h <;> omega
    · have h1 := hleaf i m
      have h2 := hleaf j n
      obtain rfl : i = j := Fin.ext (by split_ifs at h <;> omega)
      obtain rfl : m = n := Fin.ext (by omega)
      rfl
  · rintro (i | ⟨i, m⟩) (j | ⟨j, n⟩) <;> rw [pathGraph_adj]
    · rw [cat_adj_spine]
      have a1 := vi i
      have a2 := vi j
      omega
    · rw [cat_adj_leaf, Fin.ext_iff]
      have a1 := vi i
      have a2 := vl j n
      show _ ↔ j.val = i.val
      omega
    · rw [cat_leaf_adj, Fin.ext_iff]
      have a1 := vl i m
      have a2 := vi j
      show _ ↔ i.val = j.val
      omega
    · refine iff_of_false ?_ (cat_leaf_leaf _ _)
      have a1 := vl i m
      have a2 := vl j n
      omega

/-- With one leaf at the end `e` of a spine with two vertices and two leaves at the other end, the
caterpillar is `S(1,2)`. -/
theorem cat_iso_s12 (l : ℕ → ℕ) (e : ℕ) (hl : ∀ i < 2, l i = if i = e then 1 else 2) (he : e < 2)
    (hc : Fintype.card (CatVert 2 l) = 5) : Nonempty (Cat 2 l ≃g S12) := by
  have hleaf : ∀ (i : Fin 2) (m : Fin (l i)), m.val < 2 ∧ (i.val = e → m.val = 0) := by
    intro i m
    have h1 := hl i i.isLt
    have h2 := m.isLt
    split_ifs at h1 with h
    · exact ⟨by omega, fun _ => by omega⟩
    · exact ⟨by omega, fun h' => absurd h' h⟩
  let f : CatVert 2 l → Fin 5 := fun v => match v with
    | .inl i => ⟨if i.val = e then 0 else 1, by split <;> omega⟩
    | .inr x => ⟨if x.1.val = e then 2 else 3 + x.2.val, by
        have := (hleaf x.1 x.2).1
        split <;> omega⟩
  have vi : ∀ i : Fin 2, i.val < 2 ∧ ((i.val = e ∧ (f (.inl i)).val = 0) ∨
      (i.val ≠ e ∧ (f (.inl i)).val = 1)) := by
    intro i
    by_cases h : i.val = e
    · exact ⟨i.isLt, Or.inl ⟨h, if_pos h⟩⟩
    · exact ⟨i.isLt, Or.inr ⟨h, if_neg h⟩⟩
  have vl : ∀ (i : Fin 2) (m : Fin (l i)), i.val < 2 ∧ ((i.val = e ∧ (f (.inr ⟨i, m⟩)).val = 2) ∨
      (i.val ≠ e ∧ (f (.inr ⟨i, m⟩)).val = 3 + m.val)) := by
    intro i m
    by_cases h : i.val = e
    · exact ⟨i.isLt, Or.inl ⟨h, if_pos h⟩⟩
    · exact ⟨i.isLt, Or.inr ⟨h, if_neg h⟩⟩
  refine nonempty_iso_of_injective f ?_ (by simpa using hc) ?_
  · rintro (i | ⟨i, m⟩) (j | ⟨j, n⟩) h <;> have h := congrArg Fin.val h <;>
      simp only [f] at h
    · exact congrArg Sum.inl (Fin.ext (by split_ifs at h <;> omega))
    · split_ifs at h <;> omega
    · split_ifs at h <;> omega
    · have h1 := hleaf i m
      have h2 := hleaf j n
      obtain rfl : i = j := Fin.ext (by split_ifs at h <;> omega)
      obtain rfl : m = n := Fin.ext (by split_ifs at h <;> omega)
      rfl
  · rintro (i | ⟨i, m⟩) (j | ⟨j, n⟩) <;> rw [s12_adj_iff_val]
    · rw [cat_adj_spine]
      have a1 := vi i
      have a2 := vi j
      omega
    · rw [cat_adj_leaf, Fin.ext_iff]
      have a1 := vi i
      have a2 := vl j n
      show _ ↔ j.val = i.val
      omega
    · rw [cat_leaf_adj, Fin.ext_iff]
      have a1 := vl i m
      have a2 := vi j
      show _ ↔ i.val = j.val
      omega
    · refine iff_of_false ?_ (cat_leaf_leaf _ _)
      have a1 := vl i m
      have a2 := vl j n
      omega

/-- The small caterpillars that the general bound misses. Let the first and the last of the `k ≥ 2` spine
vertices have a leaf, and let `Cat k l` have 5 vertices with `k = 2` (the double star `S(1,2)`), or
`k + 2` vertices with `k ≤ 4` (the paths on 4, 5 and 6 vertices). Then for `n ≥ 7` its process on any
graph with `n` vertices stops within 3 rounds. -/
theorem lem_cat_small (k : ℕ) (l : ℕ → ℕ) (hk : 2 ≤ k) (h0 : 1 ≤ l 0) (h1 : 1 ≤ l (k - 1))
    (hsmall : (k = 2 ∧ Fintype.card (CatVert k l) = 5) ∨
      (k ≤ 4 ∧ Fintype.card (CatVert k l) = k + 2))
    (n : ℕ) (hn : 7 ≤ n) (G : SimpleGraph (Fin n)) : FMS1.runningTime (Cat k l) G ≤ 3 := by
  rcases hsmall with ⟨rfl, hc⟩ | ⟨hk4, hc⟩
  · have hs := hc
    rw [card_catVert, Fin.sum_univ_two] at hs
    simp only [Fin.val_zero, Fin.val_one] at hs
    have h1 : 1 ≤ l 1 := h1
    obtain ⟨e⟩ : Nonempty (Cat 2 l ≃g S12) := by
      rcases Nat.lt_or_ge (l 0) 2 with h | h
      · refine cat_iso_s12 l 0 (fun i hi => ?_) (by omega) hc
        interval_cases i <;> simp <;> omega
      · refine cat_iso_s12 l 1 (fun i hi => ?_) (by omega) hc
        interval_cases i <;> simp <;> omega
    rw [runningTime_congr_iso e]
    exact (Finset.le_sup' (fun G => FMS1.runningTime S12 G) (Finset.mem_univ G)).trans
      (lem_s12 n hn).1
  · obtain ⟨e⟩ : Nonempty (Cat k l ≃g pathGraph (k + 2)) := by
      refine cat_iso_path k l hk (fun i hi => ?_) hc
      rw [card_catVert] at hc
      interval_cases k <;> simp [Fin.sum_univ_succ] at hc h1 <;> interval_cases i <;> simp <;> omega
    rw [runningTime_congr_iso e]
    exact lem_path (k + 2) (by omega) G

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- In case H some cover vertex has a single exit, or two exits one of which is a leaf. -/
theorem caseH_exit (k : ℕ) (l : ℕ → ℕ) (hH : CaseH k l) :
    ∃ u x, u ∈ catCover k l ∧ x ∉ catCover k l ∧ (Cat k l).Adj u x ∧
      ((∀ y, (Cat k l).Adj u y → y ∉ catCover k l → y = x) ∨
        ∃ x', x' ≠ x ∧ x' ∉ catCover k l ∧ (Cat k l).Adj u x' ∧
          (∀ c, (Cat k l).Adj x' c → c = u) ∧
          ∀ y, (Cat k l).Adj u y → y ∉ catCover k l → y = x ∨ y = x') := by
  classical
  rcases hH with ⟨i, hi, h2, he, hs⟩ | ⟨i, hl, hc⟩
  · obtain ⟨j, hj, hl, hg⟩ := gap_pos (l := l) (i := i) (by omega)
    have he' := Nat.even_iff.1 he
    refine ⟨.inl ⟨i, by omega⟩, .inl ⟨j, by omega⟩, (inl_mem_catCover _).2 he, ?_,
      (cat_adj_spine _ _).2 (Or.inr hj.symm), Or.inl ?_⟩
    · rw [inl_mem_catCover, Nat.even_iff]
      simp only
      omega
    · intro y hy hyU
      obtain ⟨m, rfl, hm | hm⟩ := cat_bald_adj (i := ⟨i, by omega⟩) hl hy
      · refine absurd ((inl_mem_catCover _).2 ?_) hyU
        rw [← hm, gap_of_hairy hs]
        exact Even.zero
      · exact congrArg Sum.inl (Fin.ext (by simp only at hm ⊢; omega))
  · obtain ⟨hq, hadj, honly⟩ := cat_leaf_exit i hl
    have hu : (Sum.inl i : CatVert k l) ∈ catCover k l := by
      rw [inl_mem_catCover, gap_of_hairy hl]
      exact Even.zero
    have hqm := mem_exits_iff.2 ⟨hadj, hq⟩
    by_cases hx : ∃ x ∈ exits (Cat k l) (catCover k l) (.inl i), x ≠ .inr ⟨i, ⟨0, hl⟩⟩
    · obtain ⟨x, hxm, hne⟩ := hx
      obtain ⟨hxa, hxU⟩ := mem_exits_iff.1 hxm
      refine ⟨.inl i, x, hu, hxU, hxa, Or.inr ⟨_, hne.symm, hq, hadj, honly, ?_⟩⟩
      intro y hy hyU
      by_contra hno
      rw [not_or] at hno
      have : 2 < (exits (Cat k l) (catCover k l) (.inl i)).card :=
        Finset.two_lt_card.2 ⟨y, mem_exits_iff.2 ⟨hy, hyU⟩, x, hxm, _, hqm, hno.1, hno.2, hne⟩
      omega
    · refine ⟨.inl i, _, hu, hq, hadj, Or.inl fun y hy hyU => ?_⟩
      by_contra hne
      exact hx ⟨y, mem_exits_iff.2 ⟨hy, hyU⟩, hne⟩

/-- The two ends of the spine carry at least two leaves together. -/
theorem card_catVert_ge (k : ℕ) (l : ℕ → ℕ) (hk : 2 ≤ k) (h0 : 1 ≤ l 0) (h1 : 1 ≤ l (k - 1)) :
    k + 2 ≤ Fintype.card (CatVert k l) := by
  have h := Finset.add_le_sum (f := fun i : Fin k => l i) (s := Finset.univ)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
    (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin k)) (by rw [Ne, Fin.ext_iff]; simp only; omega)
  have hc : Fintype.card (CatVert k l) = k + ∑ i : Fin k, l i := by simp [CatVert]
  rw [hc]
  simp only at h
  omega

/-- The bound in case H. Let the first and the last of the `k ≥ 2` spine vertices of the caterpillar
`Cat k l` on `t` vertices have a leaf, and let it be in case H: some run of leafless spine vertices has
even length, or some spine vertex with a leaf has at most two exits. Then its process on any graph with
`n ≥ 2t` vertices has running time at most `t - 1`. (That `Cat k l` is a tree is true for all
these `k`, `l`; it is a hypothesis here because it comes for free from the abstract caterpillar.) -/
theorem lem_cat_h (k : ℕ) (l : ℕ → ℕ) (hk : 2 ≤ k) (h0 : 1 ≤ l 0) (h1 : 1 ≤ l (k - 1))
    (hT : (Cat k l).IsTree) (hH : CaseH k l)
    (n : ℕ) (hn : 2 * Fintype.card (CatVert k l) ≤ n) (G : SimpleGraph (Fin n)) :
    FMS1.runningTime (Cat k l) G + 1 ≤ Fintype.card (CatVert k l) := by
  have ht := card_catVert_ge k l hk h0 h1
  by_cases hs : (k = 2 ∧ Fintype.card (CatVert k l) = 5) ∨
      (k ≤ 4 ∧ Fintype.card (CatVert k l) = k + 2)
  · have := lem_cat_small k l hk h0 h1 hs n (by omega) G
    omega
  · obtain ⟨hU, hr⟩ := lem_cat_cover k l hk h0 h1
    obtain ⟨u, x, hu, hx, hux, hex⟩ := caseH_exit k l hH
    have := lem_few_exits (Cat k l) hT (by omega) (catCover k l) (catRank l) hU (k / 2)
      (fun u hu => (hr u hu).1) u x hu hx hux hex (by rwa [Fintype.card_fin]) G
    omega

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

variable {k : ℕ} {l : ℕ → ℕ}

/-- The number of spine positions with a leaf. -/
def hairyCount (k : ℕ) (l : ℕ → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin k => 1 ≤ l i).card

/-- A set of positions with leaves has at most `hairyCount` elements. -/
theorem card_le_hairyCount (S : Finset ℕ) (hS : ∀ i ∈ S, i < k ∧ 1 ≤ l i) :
    S.card ≤ hairyCount k l := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := Fin.val))
  intro i hi
  obtain ⟨h1, h2⟩ := hS i hi
  exact Finset.mem_image.2 ⟨⟨i, h1⟩, by simpa using h2, rfl⟩

/-- Every cover vertex is a spine vertex with even `gap`. -/
theorem exists_of_mem_catCover {u : CatVert k l} (hu : u ∈ catCover k l) :
    ∃ i : Fin k, u = .inl i ∧ Even (gap l i) := by
  rcases u with i | x
  · exact ⟨i, rfl, (inl_mem_catCover i).1 hu⟩
  · exact absurd hu (inr_notMem_catCover x)

/-- A cover vertex has a leaf, or its `gap` is at least two. -/
theorem hairy_or_two_le (h0 : 1 ≤ l 0) {i : ℕ} (he : Even (gap l i)) : 1 ≤ l i ∨ 2 ≤ gap l i := by
  rw [Nat.even_iff] at he
  by_cases h : gap l i = 0
  · exact Or.inl (hairy_of_gap h0 h)
  · right
    omega

/-- Not in case H, a cover vertex with a neighbour in the cover has a leaf. -/
theorem hairy_of_cover_adj (h0 : 1 ≤ l 0) (h1 : 1 ≤ l (k - 1)) (hH : ¬ CaseH k l) {i : Fin k}
    {v : CatVert k l} (hi : Even (gap l i)) (hv : v ∈ catCover k l) (h : (Cat k l).Adj (.inl i) v) :
    1 ≤ l i := by
  rcases hairy_or_two_le h0 hi with h' | h'
  · exact h'
  · exact absurd h ((bald_exits h1 hH i h' hi).1 v hv)

/-- Not in case H, the exits number at least three for each position with a leaf and two for each cover
vertex without. -/
theorem sum_exits_ge (h1 : 1 ≤ l (k - 1)) (hH : ¬ CaseH k l) :
    3 * hairyCount k l + 2 * baldCount k l ≤
      ∑ u ∈ catCover k l, (exits (Cat k l) (catCover k l) u).card := by
  have hd : Disjoint (Finset.univ.filter fun i : Fin k => 1 ≤ l i)
      (Finset.univ.filter fun i : Fin k => 2 ≤ gap l i ∧ Even (gap l i)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    rw [Finset.mem_filter] at hi hj
    have := gap_of_hairy hi.2
    omega
  have hsub : (Finset.univ.filter fun i : Fin k => 1 ≤ l i).disjUnion
      (Finset.univ.filter fun i : Fin k => 2 ≤ gap l i ∧ Even (gap l i)) hd ⊆
      Finset.univ.filter fun i : Fin k => Even (gap l i) := by
    intro i hi
    rw [Finset.mem_disjUnion, Finset.mem_filter, Finset.mem_filter] at hi
    rw [Finset.mem_filter]
    rcases hi with h | h
    · rw [gap_of_hairy h.2]
      exact ⟨Finset.mem_univ _, Even.zero⟩
    · exact ⟨Finset.mem_univ _, h.2.2⟩
  have hs : ∑ u ∈ catCover k l, (exits (Cat k l) (catCover k l) u).card =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => Even (gap l i)),
        (exits (Cat k l) (catCover k l) (.inl i)).card := by
    conv_lhs => rw [catCover, Finset.sum_map]
    rfl
  rw [hs]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
  rw [Finset.sum_disjUnion, hairyCount, baldCount]
  refine Nat.add_le_add ?_ ?_
  · rw [mul_comm, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun i hi => three_le_exits hH i (Finset.mem_filter.1 hi).2
  · rw [mul_comm, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun i hi => ?_
    have h := (Finset.mem_filter.1 hi).2
    exact (bald_exits h1 hH i h.1 h.2).2.ge

end EveryCaterpillar

end

section

namespace EveryCaterpillar

/-- Consecutive entries of a list with a new head. -/
theorem consec_cons_cons {S : Type*} (n m : S) (l : List S) (u v : S) :
    Consec (n :: m :: l) u v ↔ (u = n ∧ v = m) ∨ (v = n ∧ u = m) ∨ Consec (m :: l) u v := by
  unfold Consec
  rw [List.infix_cons_iff, List.infix_cons_iff (a := n)]
  simp only [List.cons_prefix_cons, List.nil_prefix, and_true]
  tauto

/-- A list with one entry has no consecutive entries. -/
theorem not_consec_singleton {S : Type*} (n u v : S) : ¬ Consec [n] u v := by
  rintro (h | h) <;> simpa using h.length_le

/-- Consecutive entries are preserved and reflected by an injective map. -/
theorem consec_map {S S' : Type*} {h : S → S'} (hh : Function.Injective h) (l : List S) (u v : S) :
    Consec (l.map h) (h u) (h v) ↔ Consec l u v := by
  have key : ∀ a b : S, [h a, h b] <:+: l.map h ↔ [a, b] <:+: l := by
    intro a b
    constructor
    · intro hi
      obtain ⟨l', hl', e⟩ := List.infix_map_iff.1 hi
      have : l' = [a, b] := (List.map_injective_iff.2 hh) (by simpa using e.symm)
      exact this ▸ hl'
    · intro hi
      exact hi.map h
  unfold Consec
  rw [key, key]

/-- The numbers below `n` with property `p`, cut into lists of consecutive numbers. Every list runs
downwards; if `n - 1` has the property, it is the first entry of the first list. -/
theorem exists_nat_blocks (p : ℕ → Prop) (n : ℕ) : ∃ P : List (List ℕ),
    P.flatten.Nodup ∧ (∀ i, i ∈ P.flatten ↔ i < n ∧ p i) ∧ (∀ l ∈ P, l ≠ []) ∧
    (∀ u v, (∃ l ∈ P, Consec l u v) ↔ (u + 1 = v ∨ v + 1 = u) ∧ (u < n ∧ p u) ∧ (v < n ∧ p v)) ∧
    ∀ m, n = m + 1 → p m → ∃ l P', P = (m :: l) :: P' := by
  induction n with
  | zero => exact ⟨[], by simp, by simp, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨P, h1, h2, h3, h4, h5⟩ := ih
    by_cases hn : p n
    · have hnot : n ∉ P.flatten := fun h => absurd ((h2 n).1 h).1 (lt_irrefl n)
      have hmem : ∀ i, (i = n ∨ i < n ∧ p i) ↔ i < n + 1 ∧ p i := by
        intro i
        constructor
        · rintro (rfl | h)
          · exact ⟨Nat.lt_succ_self _, hn⟩
          · exact ⟨by omega, h.2⟩
        · rintro ⟨h, hp⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
          · exact Or.inr ⟨h, hp⟩
          · exact Or.inl h
      by_cases hm : ∃ m, n = m + 1 ∧ p m
      · obtain ⟨m, rfl, hpm⟩ := hm
        obtain ⟨l, P', rfl⟩ := h5 m rfl hpm
        refine ⟨((m + 1) :: m :: l) :: P', ?_, ?_, ?_, ?_, ?_⟩
        · exact List.nodup_cons.2 ⟨hnot, h1⟩
        · intro i
          rw [← hmem, ← h2]
          exact List.mem_cons
        · intro l' hl'
          rcases List.mem_cons.1 hl' with rfl | hl'
          · exact List.cons_ne_nil _ _
          · exact h3 l' (List.mem_cons_of_mem _ hl')
        · intro u v
          have h4' := h4 u v
          simp only [List.mem_cons, exists_eq_or_imp] at h4' ⊢
          rw [consec_cons_cons, or_assoc, or_assoc, h4', ← hmem u, ← hmem v]
          constructor
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h)
            · exact ⟨Or.inr rfl, Or.inl rfl, Or.inr ⟨by omega, hpm⟩⟩
            · exact ⟨Or.inl rfl, Or.inr ⟨by omega, hpm⟩, Or.inl rfl⟩
            · exact ⟨h.1, Or.inr h.2.1, Or.inr h.2.2⟩
          · rintro ⟨h, hu | hu, hv | hv⟩
            · omega
            · exact Or.inl ⟨hu, by omega⟩
            · exact Or.inr (Or.inl ⟨hv, by omega⟩)
            · exact Or.inr (Or.inr ⟨h, hu, hv⟩)
        · intro m' hm' _
          obtain rfl : m + 1 = m' := by omega
          exact ⟨_, _, rfl⟩
      · refine ⟨[n] :: P, ?_, ?_, ?_, ?_, ?_⟩
        · exact List.nodup_cons.2 ⟨hnot, h1⟩
        · intro i
          rw [← hmem, ← h2]
          exact List.mem_cons
        · intro l' hl'
          rcases List.mem_cons.1 hl' with rfl | hl'
          · exact List.cons_ne_nil _ _
          · exact h3 l' hl'
        · intro u v
          simp only [List.mem_cons, exists_eq_or_imp]
          rw [h4, ← hmem u, ← hmem v]
          constructor
          · rintro (h | h)
            · exact absurd h (not_consec_singleton _ _ _)
            · exact ⟨h.1, Or.inr h.2.1, Or.inr h.2.2⟩
          · rintro ⟨h, hu | hu, hv | hv⟩
            · omega
            · exact absurd ⟨v, by omega, hv.2⟩ hm
            · exact absurd ⟨u, by omega, hu.2⟩ hm
            · exact Or.inr ⟨h, hu, hv⟩
        · intro m' hm' _
          obtain rfl : n = m' := by omega
          exact ⟨_, _, rfl⟩
    · have hmem : ∀ i, (i < n ∧ p i) ↔ i < n + 1 ∧ p i := by
        intro i
        constructor
        · exact fun h => ⟨by omega, h.2⟩
        · rintro ⟨h, hp⟩
          have : i ≠ n := by
            rintro rfl
            exact hn hp
          exact ⟨by omega, hp⟩
      refine ⟨P, h1, ?_, h3, ?_, ?_⟩
      · intro i
        rw [h2, hmem]
      · intro u v
        rw [h4, hmem, hmem]
      · intro m hm hp
        obtain rfl : n = m := by omega
        exact absurd hp hn

/-- If the vertices of `F` have different numbers below `n`, and adjacent means that the numbers differ
by one, then `F` is a disjoint union of paths. -/
theorem exists_pathBlocks_of_numbering {S : Type*} (F : SimpleGraph S) (h : S → ℕ)
    (hh : Function.Injective h) (n : ℕ) (hn : ∀ s, h s < n)
    (hF : ∀ u v, F.Adj u v ↔ h u + 1 = h v ∨ h v + 1 = h u) : ∃ P, IsPathBlocks F P := by
  obtain ⟨Q, h1, h2, h3, h4, -⟩ := exists_nat_blocks (fun i => i ∈ Set.range h) n
  have lift1 : ∀ l : List ℕ, (∀ i ∈ l, i ∈ Set.range h) → ∃ l' : List S, l'.map h = l := by
    intro l hl
    have : l ∈ Set.range (List.map h) := by
      rw [Set.range_list_map]
      exact hl
    exact this
  have lift2 : ∃ P : List (List S), P.map (List.map h) = Q := by
    have : Q ∈ Set.range (List.map (List.map h)) := by
      rw [Set.range_list_map]
      intro l hl
      exact lift1 l fun i hi => ((h2 i).1 (List.mem_flatten.2 ⟨l, hl, hi⟩)).2
    exact this
  obtain ⟨P, rfl⟩ := lift2
  rw [← List.map_flatten] at h1 h2
  refine ⟨P, h1.of_map h, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨w, hw, e⟩ := List.mem_map.1 ((h2 (h v)).2 ⟨hn v, v, rfl⟩)
    exact hh e ▸ hw
  · rintro l hl rfl
    exact h3 [] (List.mem_map.2 ⟨[], hl, rfl⟩) rfl
  · intro u v
    have := h4 (h u) (h v)
    rw [hF]
    constructor
    · intro hc
      obtain ⟨l, hl, hc⟩ := this.2 ⟨hc, ⟨hn u, u, rfl⟩, hn v, v, rfl⟩
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
      exact ⟨l', hl', (consec_map hh _ _ _).1 hc⟩
    · rintro ⟨l, hl, hc⟩
      exact (this.1 ⟨_, List.mem_map.2 ⟨l, hl, rfl⟩, (consec_map hh _ _ _).2 hc⟩).1

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- The part of a caterpillar inside its explicit cover is a linear forest: the graph induced by `Cat k l`
on `catCover k l` is a disjoint union of paths. -/
theorem lem_cat_blocks (k : ℕ) (l : ℕ → ℕ) :
    ∃ P, IsPathBlocks ((Cat k l).induce (catCover k l : Set (CatVert k l))) P := by
  have hs : ∀ s : (catCover k l : Set (CatVert k l)), ∃ i : Fin k, s.1 = .inl i := by
    rintro ⟨i | x, hx⟩
    · exact ⟨i, rfl⟩
    · exact absurd hx (inr_notMem_catCover x)
  choose f hf using hs
  refine exists_pathBlocks_of_numbering _ (fun s => (f s).val) ?_ k (fun s => (f s).isLt) ?_
  · intro s t h
    refine Subtype.ext ?_
    rw [hf s, hf t, Fin.ext h]
  · intro s t
    rw [comap_adj]
    change (Cat k l).Adj s.1 t.1 ↔ _
    rw [hf s, hf t, cat_adj_spine]

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- Edges of a tree sorted by a vertex cover `U`: the number of vertices of `T` is one more than the number
of edges inside `U` plus the sum of the numbers of exits of the vertices of `U`. -/
theorem lem_edge_count {W : Type*} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree) (U : Finset W)
    (hU : T.IsVertexCover (U : Set W)) :
    Fintype.card W = 1 + (T.induce (U : Set W)).edgeSet.ncard + ∑ u ∈ U, (exits T U u).card := by
  classical
  have hcard := hT.card_edgeFinset
  have hin : (T.induce (U : Set W)).edgeSet.ncard
      = ((T.induce (U : Set W)).edgeFinset.image (Sym2.map Subtype.val)).card := by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      ← Set.ncard_coe_finset, coe_edgeFinset]
  have hmem : ∀ u x, x ∈ exits T U u ↔ T.Adj u x ∧ x ∉ U := by
    intro u x
    simp [exits]
  have hout : ∑ u ∈ U, (exits T U u).card
      = (U.biUnion fun u => (exits T U u).image fun x => s(u, x)).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_image_of_injective]
      intro a b h
      exact Sym2.congr_right.1 h
    · intro u hu w hw huw
      refine Finset.disjoint_left.2 ?_
      intro e he he'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨y, hy, h⟩ := Finset.mem_image.1 he'
      rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
      · exact huw h.symm
      · exact ((hmem u x).1 hx).2 (h ▸ hw)
  have hsplit : T.edgeFinset = (T.induce (U : Set W)).edgeFinset.image (Sym2.map Subtype.val) ∪
      U.biUnion fun u => (exits T U u).image fun x => s(u, x) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
    rw [mem_edgeFinset, mem_edgeSet, Finset.mem_union]
    constructor
    · intro h
      by_cases ha : a ∈ U
      · by_cases hb : b ∈ U
        · left
          refine Finset.mem_image.2 ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
          rw [mem_edgeFinset, mem_edgeSet]
          exact h
        · right
          exact Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_image.2 ⟨b, (hmem a b).2 ⟨h, hb⟩, rfl⟩⟩
      · have hb : b ∈ U := by
          rcases hU h with h' | h'
          · exact absurd h' ha
          · exact h'
        right
        exact Finset.mem_biUnion.2
          ⟨b, hb, Finset.mem_image.2 ⟨a, (hmem b a).2 ⟨h.symm, ha⟩, Sym2.eq_swap⟩⟩
    · rintro (h | h)
      · obtain ⟨e, he, h⟩ := Finset.mem_image.1 h
        induction e using Sym2.ind with
        | _ x y =>
        rw [mem_edgeFinset, mem_edgeSet] at he
        have he' : T.Adj x.1 y.1 := he
        rw [← mem_edgeSet, ← h]
        exact he'
      · obtain ⟨u, -, h⟩ := Finset.mem_biUnion.1 h
        obtain ⟨x, hx, h⟩ := Finset.mem_image.1 h
        rw [← mem_edgeSet, ← h]
        exact ((hmem u x).1 hx).1
  have hdis : Disjoint ((T.induce (U : Set W)).edgeFinset.image (Sym2.map Subtype.val))
      (U.biUnion fun u => (exits T U u).image fun x => s(u, x)) := by
    refine Finset.disjoint_left.2 ?_
    intro e he he'
    obtain ⟨u, -, h⟩ := Finset.mem_biUnion.1 he'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨e, -, h⟩ := Finset.mem_image.1 he
    have hxe : x ∈ Sym2.map Subtype.val e := h ▸ Sym2.mem_mk_right u x
    obtain ⟨y, -, hy⟩ := Sym2.mem_map.1 hxe
    exact ((hmem u x).1 hx).2 (hy ▸ y.2)
  rw [hin, hout, ← hcard, hsplit, Finset.card_union_of_disjoint hdis]
  omega

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- The lists `A` of the forest are regrouped to lists `B` of the same lengths and with the same
entries, the other lists `R` are kept. -/
theorem hStep_adj_of_regroup {S : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (H : SimpleGraph S) (x y : S) (A B R : List (List S))
    (hp : P.Perm (A ++ R)) (hlen : (B.map List.length).Perm (A.map List.length))
    (hfl : B.flatten.Perm A.flatten) (hR : ∀ l ∈ R, l.IsChain H.Adj)
    (hB : ∀ l ∈ B, l.IsChain fun u v => H.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x))
    (hxy : ∃ l ∈ B, Consec l x y) : (FMS1.hStep F H).Adj x y := by
  refine lem_forest_step F P hP H x y (B ++ R) ?_ ?_ ?_ ?_
  · refine List.Perm.trans ?_ (hp.map List.length).symm
    rw [List.map_append, List.map_append]
    exact hlen.append_right _
  · have h : (B ++ R).flatten.Perm P.flatten := by
      refine List.Perm.trans ?_ hp.flatten.symm
      rw [List.flatten_append, List.flatten_append]
      exact hfl.append_right _
    exact h.nodup_iff.2 hP.nodup
  · intro l hl
    rcases List.mem_append.1 hl with h | h
    · exact hB l h
    · exact (hR l h).imp fun _ _ => Or.inl
  · obtain ⟨l, hl, h⟩ := hxy
    exact ⟨l, List.mem_append_left _ hl, h⟩

/-- Round 2 of L8(c): if the blocks are cliques, all pairs between a block `K` and a longer block `K'`
are added. -/
theorem unequal_round_two {S : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (H : SimpleGraph S)
    (hcl : ∀ l ∈ P, ∀ u ∈ l, ∀ v ∈ l, u ≠ v → H.Adj u v) (K K' : List S) (hK : K ∈ P)
    (hK' : K' ∈ P) (hlt : K.length < K'.length) (x y : S) (hx : x ∈ K) (hy : y ∈ K') :
    (FMS1.hStep F H).Adj x y := by
  have hnd : ∀ l ∈ P, l.Nodup := (List.nodup_flatten.1 hP.nodup).1
  obtain ⟨R, hR⟩ := exists_perm_cons_cons hK hK' (by rintro rfl; omega)
  obtain ⟨K0, h0⟩ := exists_perm_cons hx
  obtain ⟨M, hM⟩ := exists_perm_cons hy
  have l0 := h0.length_eq
  have lM := hM.length_eq
  rw [List.length_cons] at l0 lM
  have c0 : (K0 ++ [x]).IsChain H.Adj := by
    have hp : K.Perm (K0 ++ [x]) := h0.trans (List.perm_append_singleton x K0).symm
    exact isChain_of_clique (hp.nodup_iff.1 (hnd K hK)) fun u hu v hv =>
      hcl K hK u (hp.mem_iff.2 hu) v (hp.mem_iff.2 hv)
  have cM : (y :: M).IsChain H.Adj :=
    isChain_of_clique (hM.nodup_iff.1 (hnd K' hK')) fun u hu v hv =>
      hcl K' hK' u (hM.mem_iff.2 hu) v (hM.mem_iff.2 hv)
  -- the first `n` entries of `M` go to the long sequence
  obtain ⟨n, hn⟩ : ∃ n, n + K.length + 1 = K'.length := ⟨K'.length - K.length - 1, by omega⟩
  have hsplit : (y :: M.take n) ++ M.drop n = y :: M := by
    rw [List.cons_append, List.take_append_drop]
  have c1 : (y :: M.take n).IsChain H.Adj :=
    cM.infix ⟨[], M.drop n, by rw [List.nil_append, hsplit]⟩
  have c2 : (M.drop n).IsChain H.Adj := cM.infix ⟨y :: M.take n, [], by rw [List.append_nil, hsplit]⟩
  refine hStep_adj_of_regroup F P hP H x y [K, K'] [K0 ++ x :: y :: M.take n, M.drop n] R hR
    ?_ ?_ ?_ ?_ ⟨_, List.mem_cons_self, Or.inl ⟨K0, M.take n, by simp⟩⟩
  · have e1 : (K0 ++ x :: y :: M.take n).length = K'.length := by
      simp only [List.length_append, List.length_cons, List.length_take]
      omega
    have e2 : (M.drop n).length = K.length := by
      rw [List.length_drop]
      omega
    simp only [List.map_cons, List.map_nil, e1, e2]
    exact List.Perm.swap _ _ _
  · have e : [K0 ++ x :: y :: M.take n, M.drop n].flatten = K0 ++ x :: (y :: M) := by
      rw [← hsplit]
      simp
    rw [e]
    have e' : [K, K'].flatten = K ++ K' := by simp
    rw [e']
    exact List.perm_middle.trans ((h0.append hM).symm)
  · intro l hl
    exact isChain_of_clique (hnd l (hR.mem_iff.2 (by simp [hl]))) (hcl l (hR.mem_iff.2 (by simp [hl])))
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact isChain_join (c0.imp fun _ _ => Or.inl) (Or.inr (Or.inl ⟨rfl, rfl⟩))
        (c1.imp fun _ _ => Or.inl)
    · exact c2.imp fun _ _ => Or.inl

/-- Round 3 of L8(c): all pairs between two blocks `K`, `K'` of the same length are added, if there is a
block `C` of another length that is completely joined to both. -/
theorem unequal_round_three {S : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (H : SimpleGraph S)
    (hcl : ∀ l ∈ P, ∀ u ∈ l, ∀ v ∈ l, u ≠ v → H.Adj u v)
    (hcr : ∀ l ∈ P, ∀ l' ∈ P, l.length ≠ l'.length → ∀ u ∈ l, ∀ v ∈ l', H.Adj u v)
    (K K' C : List S) (hK : K ∈ P) (hK' : K' ∈ P) (hC : C ∈ P) (hne : K ≠ K')
    (hKK : K.length = K'.length) (hKC : K.length ≠ C.length)
    (x y : S) (hx : x ∈ K) (hy : y ∈ K') : (FMS1.hStep F H).Adj x y := by
  have hnd : ∀ l ∈ P, l.Nodup := (List.nodup_flatten.1 hP.nodup).1
  have hch : ∀ l ∈ P, ∀ m, l.Perm m → m.IsChain H.Adj := fun l hl m hm =>
    isChain_of_clique (hm.nodup_iff.1 (hnd l hl)) fun u hu v hv =>
      hcl l hl u (hm.mem_iff.2 hu) v (hm.mem_iff.2 hv)
  obtain ⟨R', hR'⟩ := exists_perm_cons_cons hK hK' hne
  have hC' : C ∈ R' := by
    have := hR'.mem_iff.1 hC
    simp only [List.mem_cons] at this
    rcases this with rfl | rfl | h
    · exact absurd rfl hKC
    · exact absurd hKK hKC
    · exact h
  obtain ⟨R, hR⟩ := exists_perm_cons hC'
  have hp : P.Perm ([K, K', C] ++ R) := hR'.trans ((hR.cons K').cons K)
  have hRc : ∀ l ∈ R, l.IsChain H.Adj := fun l hl =>
    hch l (hp.mem_iff.2 (List.mem_append_right _ hl)) l (List.Perm.refl _)
  obtain ⟨K0, h0⟩ := exists_perm_cons hx
  obtain ⟨M, hM⟩ := exists_perm_cons hy
  have l0 := h0.length_eq
  have lM := hM.length_eq
  rw [List.length_cons] at l0 lM
  have hCpos : 0 < C.length := List.length_pos_iff.2 (hP.ne_nil C hC)
  have e' : [K, K', C].flatten = K ++ (K' ++ C) := by simp
  rcases Nat.eq_zero_or_pos K0.length with hz | hpos
  · -- both blocks are single vertices
    obtain rfl := List.length_eq_zero_iff.1 hz
    obtain rfl := List.length_eq_zero_iff.1 (show M.length = 0 by omega)
    obtain rfl := List.perm_singleton.1 h0
    obtain rfl := List.perm_singleton.1 hM
    match C, hC, hKC, hCpos with
    | [c], _, h, _ => exact absurd rfl h
    | c :: d :: D, hC, hKC, _ =>
      have cD : D.IsChain H.Adj := (hch _ hC _ (List.Perm.refl _)).infix ⟨[c, d], [], by simp⟩
      refine hStep_adj_of_regroup F P hP H x y _ [y :: x :: D, [c], [d]] R hp ?_ ?_ hRc ?_
        ⟨_, List.mem_cons_self, Or.inr ⟨[], D, by simp⟩⟩
      · simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil]
        exact (List.perm_append_comm (l₁ := [_]) (l₂ := [_, _]))
      · have e : [y :: x :: D, [c], [d]].flatten = [y] ++ ([x] ++ (D ++ [c, d])) := by simp
        rw [e, e']
        refine List.Perm.trans ?_ (List.perm_append_comm_assoc [y] [x] (c :: d :: D))
        exact ((List.perm_append_comm (l₁ := D) (l₂ := [c, d])).append_left _).append_left _
      · intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · refine List.isChain_cons_cons.2 ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩
          have : (x :: D).IsChain H.Adj := by
            cases D with
            | nil => simp
            | cons e D =>
              exact List.isChain_cons_cons.2
                ⟨hcr [x] hK _ hC hKC x (by simp) e (by simp), cD⟩
          exact this.imp fun _ _ => Or.inl
        · simp
        · simp
  · -- `z` is the last entry of `K'`
    obtain ⟨M1, z, rfl⟩ : ∃ M1 z, M = M1 ++ [z] :=
      ⟨M.dropLast, M.getLast (List.length_pos_iff.1 (by omega)),
        (List.dropLast_append_getLast _).symm⟩
    have hz : z ∈ K' := hM.mem_iff.2 (by simp)
    rw [List.length_append, List.length_singleton] at lM
    have c0 : K0.IsChain H.Adj := (hch K hK _ h0).infix ⟨[x], [], by simp⟩
    have c1 : (y :: M1).IsChain H.Adj := (hch K' hK' _ hM).infix ⟨[], [z], by simp⟩
    have cC : C.IsChain H.Adj := hch C hC C (List.Perm.refl _)
    have cW : (K0 ++ (C ++ [z])).IsChain H.Adj := by
      refine List.isChain_append.2 ⟨c0, List.isChain_append.2 ⟨cC, by simp, ?_⟩, ?_⟩
      · intro u hu v hv
        have hv' : z = v := by simpa using hv
        subst hv'
        exact hcr C hC K' hK' (by omega) u (List.mem_of_mem_getLast? hu) z hz
      · intro u hu v hv
        rw [List.head?_append_of_ne_nil _ (hP.ne_nil C hC)] at hv
        exact hcr K hK C hC hKC u (h0.mem_iff.2 (by simp [List.mem_of_mem_getLast? hu])) v
          (List.mem_of_mem_head? hv)
    generalize hW : K0 ++ (C ++ [z]) = W at cW
    have lW : W.length = K.length + C.length := by
      rw [← hW]
      simp only [List.length_append, List.length_singleton]
      omega
    refine hStep_adj_of_regroup F P hP H x y _
      [x :: y :: M1, W.take K.length, W.drop K.length] R hp ?_ ?_ hRc ?_
      ⟨_, List.mem_cons_self, Or.inl ⟨[], M1, by simp⟩⟩
    · have e1 : (x :: y :: M1).length = K.length := by
        simp only [List.length_cons]
        omega
      have e2 : (W.take K.length).length = K'.length := by
        rw [List.length_take]
        omega
      have e3 : (W.drop K.length).length = C.length := by
        rw [List.length_drop]
        omega
      simp only [List.map_cons, List.map_nil, e1, e2, e3]
      exact List.Perm.refl _
    · have e : [x :: y :: M1, W.take K.length, W.drop K.length].flatten
          = x :: ((y :: M1) ++ (K0 ++ (C ++ [z]))) := by
        rw [hW]
        simp
      rw [e, e']
      refine List.Perm.trans ?_ (h0.append (hM.append_right C)).symm
      rw [List.cons_append]
      refine List.Perm.cons x ?_
      change ((y :: M1) ++ (K0 ++ (C ++ [z]))).Perm (K0 ++ (y :: (M1 ++ [z]) ++ C))
      refine (List.perm_append_comm_assoc (y :: M1) K0 (C ++ [z])).trans (List.Perm.append_left K0 ?_)
      have : y :: (M1 ++ [z]) ++ C = (y :: M1) ++ ([z] ++ C) := by simp
      rw [this]
      exact List.perm_append_comm.append_left _
    · intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact List.isChain_cons_cons.2 ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), c1.imp fun _ _ => Or.inl⟩
      · exact (cW.infix (List.take_prefix _ W).isInfix).imp fun _ _ => Or.inl
      · exact (cW.infix (List.drop_suffix _ W).isInfix).imp fun _ _ => Or.inl

/-- Linear forests with paths of different lengths. If `F` is the disjoint union of the paths listed in
`P`, and two of the lists have different lengths, then the `F`-process on the vertex set of `F` itself,
from any graph `H` that contains `F`, is complete after 4 rounds. -/
theorem lem_forest_unequal {S : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (hne : ∃ l ∈ P, ∃ l' ∈ P, l.length ≠ l'.length)
    (H : SimpleGraph S) (hH : F ≤ H) : FMS1.hProcess F H 4 = ⊤ := by
  have h2 : ∀ l ∈ P, ∀ u ∈ l, ∀ v ∈ l, u ≠ v → (FMS1.hProcess F H 2).Adj u v := fun l hl =>
    (lem_forest_blocks F P hP H P (List.Perm.refl _) hP.nodup (hP.isChain hH) l hl).2
  have h3 : ∀ l ∈ P, ∀ l' ∈ P, l.length ≠ l'.length → ∀ u ∈ l, ∀ v ∈ l',
      (FMS1.hProcess F H 3).Adj u v := by
    intro l hl l' hl' h u hu v hv
    rw [hProcess_succ]
    rcases Nat.lt_or_gt_of_ne h with h | h
    · exact unequal_round_two F P hP _ h2 l l' hl hl' h u v hu hv
    · exact (unequal_round_two F P hP _ h2 l' l hl' hl h v u hv hu).symm
  have m23 := hProcess_monotone F H (show 2 ≤ 3 by omega)
  have m34 := hProcess_monotone F H (show 3 ≤ 4 by omega)
  refine top_le_iff.1 fun x y hxy => ?_
  have hxy : x ≠ y := hxy.ne
  obtain ⟨K, hK, hx⟩ := List.mem_flatten.1 (hP.mem x)
  obtain ⟨K', hK', hy⟩ := List.mem_flatten.1 (hP.mem y)
  by_cases e : K = K'
  · subst e
    exact m34 (m23 (h2 K hK x hx y hy hxy))
  by_cases hl : K.length = K'.length
  · obtain ⟨C, hC, hCK⟩ : ∃ C ∈ P, K.length ≠ C.length := by
      obtain ⟨l, h, l', h', hll⟩ := hne
      by_cases e1 : K.length = l.length
      · exact ⟨l', h', fun e2 => hll (e1.symm.trans e2)⟩
      · exact ⟨l, h, e1⟩
    rw [hProcess_succ]
    exact unequal_round_three F P hP _ (fun l hl u hu v hv huv => m23 (h2 l hl u hu v hv huv)) h3
      K K' C hK hK' hC e hl hCK x y hx hy
  · exact m34 (h3 K hK K' hK' hl x hx y hy)

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- The vertex set is partitioned into the lists of `C`; each list is a clique of `H`, and its length is
a multiple of `a`. -/
structure IsCliqueParts {S : Type*} (H : SimpleGraph S) (a : ℕ) (C : List (List S)) : Prop where
  nodup : C.flatten.Nodup
  mem : ∀ v, v ∈ C.flatten
  dvd : ∀ l ∈ C, a ∣ l.length
  clique : ∀ l ∈ C, ∀ u ∈ l, ∀ v ∈ l, u ≠ v → H.Adj u v

theorem IsCliqueParts.mono {S : Type*} {H H' : SimpleGraph S} {a : ℕ} {C : List (List S)}
    (h : IsCliqueParts H a C) (hH : H ≤ H') : IsCliqueParts H' a C :=
  ⟨h.nodup, h.mem, h.dvd, fun l hl u hu v hv huv => hH (h.clique l hl u hu v hv huv)⟩

theorem IsCliqueParts.perm {S : Type*} {H : SimpleGraph S} {a : ℕ} {C C' : List (List S)}
    (h : IsCliqueParts H a C) (hp : C.Perm C') : IsCliqueParts H a C' :=
  ⟨hp.flatten.nodup_iff.1 h.nodup, fun v => hp.flatten.mem_iff.1 (h.mem v),
    fun l hl => h.dvd l (hp.mem_iff.2 hl), fun l hl => h.clique l (hp.mem_iff.2 hl)⟩

/-- One round for paths of equal length `a`: the pair `xy` starts one sequence of length `a`, and all
other vertices are arranged in chains whose lengths are multiples of `a`. -/
theorem hStep_adj_of_cut {S : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (a : ℕ) (ha : 0 < a) (hlen : ∀ l ∈ P, l.length = a)
    (H : SimpleGraph S) (x y : S) (T : List S) (L : List (List S))
    (hT : (x :: y :: T).length = a) (hTc : (y :: T).IsChain H.Adj)
    (hL : ∀ l ∈ L, a ∣ l.length ∧ l.IsChain H.Adj)
    (hp : ((x :: y :: T) ++ L.flatten).Perm P.flatten) : (FMS1.hStep F H).Adj x y := by
  obtain ⟨Q, h1, h2⟩ := exists_cut_all a L hL
  have hQ : ∀ l ∈ (x :: y :: T) :: Q, l.length = a := by
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact hT
    · exact (h2 l hl).1
  have hf : ((x :: y :: T) :: Q).flatten.Perm P.flatten := by
    rw [List.flatten_cons, h1]
    exact hp
  have e1 : ((x :: y :: T) :: Q).map List.length = List.replicate (Q.length + 1) a :=
    List.eq_replicate_iff.2 ⟨by simp, by
      intro b hb
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hb
      exact hQ l hl⟩
  have e2 : P.map List.length = List.replicate P.length a :=
    List.eq_replicate_iff.2 ⟨by simp, by
      intro b hb
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hb
      exact hlen l hl⟩
  have e3 : Q.length + 1 = P.length := by
    have h5 := hf.length_eq
    rw [List.length_flatten, List.length_flatten, e1, e2, List.sum_replicate,
      List.sum_replicate, smul_eq_mul, smul_eq_mul] at h5
    exact Nat.eq_of_mul_eq_mul_right ha h5
  refine lem_forest_step F P hP H x y ((x :: y :: T) :: Q) (by rw [e1, e2, e3])
    (hf.nodup_iff.2 hP.nodup) ?_ ⟨_, List.mem_cons_self, Or.inl ⟨[], T, by simp⟩⟩
  intro l hl
  rcases List.mem_cons.1 hl with rfl | hl
  · exact List.isChain_cons_cons.2 ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), hTc.imp fun _ _ => Or.inl⟩
  · exact (h2 l hl).2.imp fun _ _ => Or.inl

/-- (d1) of L8(d): an edge `x'y'` between the cliques `K` and `K'` gives all pairs `xy` between them with
`x ≠ x'` and `y ≠ y'` one round later. -/
theorem hStep_adj_of_cross {S : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (a : ℕ) (ha : 3 ≤ a) (hlen : ∀ l ∈ P, l.length = a)
    (H : SimpleGraph S) (K K' : List S) (R : List (List S))
    (hC : IsCliqueParts H a (K :: K' :: R)) (x' y' x y : S) (hx' : x' ∈ K) (hy' : y' ∈ K')
    (hx : x ∈ K) (hy : y ∈ K') (hxx : x ≠ x') (hyy : y ≠ y') (h : H.Adj x' y') :
    (FMS1.hStep F H).Adj x y := by
  have hnd : ∀ l ∈ K :: K' :: R, l.Nodup := (List.nodup_flatten.1 hC.nodup).1
  have hch : ∀ l ∈ K :: K' :: R, ∀ m, l.Perm m → m.IsChain H.Adj := fun l hl m hm =>
    isChain_of_clique (hm.nodup_iff.1 (hnd l hl)) fun u hu v hv =>
      hC.clique l hl u (hm.mem_iff.2 hu) v (hm.mem_iff.2 hv)
  obtain ⟨K0, h0⟩ := exists_perm_cons_cons hx hx' hxx
  obtain ⟨N, hN⟩ := exists_perm_cons_cons hy hy' hyy
  have l0 := h0.length_eq
  have lN := hN.length_eq
  simp only [List.length_cons] at l0 lN
  obtain ⟨p, hp⟩ := hC.dvd K (by simp)
  obtain ⟨q, hq⟩ := hC.dvd K' (by simp)
  have hqa : a ≤ K'.length := Nat.le_of_dvd (by omega) ⟨q, hq⟩
  -- `N` is divided into `T` (for the first sequence) and `N'`
  obtain ⟨T, N', rfl, hT⟩ : ∃ T N', N = T ++ N' ∧ T.length + 2 = a :=
    ⟨N.take (a - 2), N.drop (a - 2), (List.take_append_drop _ _).symm, by
      rw [List.length_take]
      omega⟩
  rw [List.length_append] at lN
  have p1 : K'.Perm ((y :: T) ++ (y' :: N')) := by
    refine hN.trans ?_
    rw [List.cons_append]
    exact (List.perm_middle.symm).cons y
  have c1 := hch K' (by simp) _ p1
  have p2 : K.Perm ([x] ++ (K0 ++ [x'])) :=
    h0.trans ((List.perm_append_singleton x' K0).symm.cons x)
  have c2 := hch K (by simp) _ p2
  refine hStep_adj_of_cut F P hP a (by omega) hlen H x y T ((K0 ++ x' :: y' :: N') :: R)
    (by simp only [List.length_cons]; omega) (c1.infix ⟨[], y' :: N', by simp⟩) ?_ ?_
  · intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · refine ⟨?_, isChain_join (c2.infix ⟨[x], [], by simp⟩) h (c1.infix ⟨y :: T, [], by simp⟩)⟩
      have e : (K0 ++ x' :: y' :: N').length + a = K.length + K'.length := by
        simp only [List.length_append, List.length_cons]
        omega
      refine (Nat.dvd_add_left (Nat.dvd_refl a)).1 ?_
      rw [e]
      exact Nat.dvd_add ⟨p, hp⟩ ⟨q, hq⟩
    · exact ⟨hC.dvd l (by simp [hl]), hch l (by simp [hl]) l (List.Perm.refl _)⟩
  · have h1 : (K :: K' :: R).flatten.Perm P.flatten :=
      (List.perm_ext_iff_of_nodup hC.nodup hP.nodup).2 fun v => by simp only [hC.mem v, hP.mem v]
    refine List.Perm.trans ?_ h1
    have e1 : (x :: y :: T) ++ ((K0 ++ x' :: y' :: N') :: R).flatten
        = [x] ++ ((y :: T) ++ ((K0 ++ [x']) ++ ((y' :: N') ++ R.flatten))) := by simp
    have e2 : (K :: K' :: R).flatten = K ++ (K' ++ R.flatten) := by simp
    rw [e1, e2]
    refine List.Perm.trans ?_ (p2.append (p1.append_right _)).symm
    rw [List.append_assoc [x], List.append_assoc (y :: T)]
    exact (List.perm_append_comm_assoc _ _ _).append_left _

/-- The merging step of L8(d): an edge between two cliques of the partition makes them one clique two
rounds later. -/
theorem IsCliqueParts.merge {S : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (a : ℕ) (ha : 3 ≤ a) (hlen : ∀ l ∈ P, l.length = a)
    (H : SimpleGraph S) (K K' : List S) (R : List (List S))
    (hC : IsCliqueParts H a (K :: K' :: R)) (x' y' : S) (hx' : x' ∈ K) (hy' : y' ∈ K')
    (h : H.Adj x' y') :
    IsCliqueParts (FMS1.hStep F (FMS1.hStep F H)) a ((K ++ K') :: R) := by
  have s1 := le_hStep F H
  have s2 := le_hStep F (FMS1.hStep F H)
  have hC1 := hC.mono s1
  have hC2 := hC1.mono s2
  -- a third vertex in each of the two lists
  have third : ∀ l ∈ K :: K' :: R, ∀ u v : S, u ∈ l → ∃ w ∈ l, w ≠ u ∧ w ≠ v := by
    intro l hl u v hu
    have hn : l.Nodup := (List.nodup_flatten.1 hC.nodup).1 l hl
    have h3 : 3 ≤ l.length :=
      ha.trans (Nat.le_of_dvd (List.length_pos_of_mem hu) (hC.dvd l hl))
    by_contra hno
    push Not at hno
    have hsub : l ⊆ [u, v] := by
      intro w hw
      by_cases e : w = u
      · simp [e]
      · simp [hno w hw e]
    have := (hn.subperm hsub).length_le
    simp only [List.length_cons, List.length_nil] at this
    omega
  have d1 : ∀ x ∈ K, ∀ y ∈ K', x ≠ x' → y ≠ y' → (FMS1.hStep F H).Adj x y :=
    fun x hx y hy hxx hyy =>
      hStep_adj_of_cross F P hP a ha hlen H K K' R hC x' y' x y hx' hy' hx hy hxx hyy h
  have cross : ∀ x ∈ K, ∀ y ∈ K', (FMS1.hStep F (FMS1.hStep F H)).Adj x y := by
    intro x hx y hy
    by_cases e1 : x = x'
    · by_cases e2 : y = y'
      · rw [e1, e2]
        exact s2 (s1 h)
      · obtain ⟨x2, hx2, n1, -⟩ := third K (by simp) x' x' hx'
        obtain ⟨y2, hy2, n2, n3⟩ := third K' (by simp) y y' hy
        exact hStep_adj_of_cross F P hP a ha hlen _ K K' R hC1 x2 y2 x y hx2 hy2 hx hy
          (by rw [e1]; exact n1.symm) n2.symm (d1 x2 hx2 y2 hy2 n1 n3)
    · by_cases e2 : y = y'
      · obtain ⟨x2, hx2, n1, n2⟩ := third K (by simp) x x' hx
        obtain ⟨y2, hy2, n3, -⟩ := third K' (by simp) y' y' hy'
        exact hStep_adj_of_cross F P hP a ha hlen _ K K' R hC1 x2 y2 x y hx2 hy2 hx hy
          n1.symm (by rw [e2]; exact n3.symm) (d1 x2 hx2 y2 hy2 n2 n3)
      · exact s2 (d1 x hx y hy e1 e2)
  have e : ((K ++ K') :: R).flatten = (K :: K' :: R).flatten := by simp
  refine ⟨by rw [e]; exact hC.nodup, by rw [e]; exact hC.mem, ?_, ?_⟩
  · intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · rw [List.length_append]
      exact Nat.dvd_add (hC.dvd K (by simp)) (hC.dvd K' (by simp))
    · exact hC.dvd l (by simp [hl])
  · intro l hl u hu v hv huv
    rcases List.mem_cons.1 hl with rfl | hl
    · rcases List.mem_append.1 hu with hu | hu <;> rcases List.mem_append.1 hv with hv | hv
      · exact hC2.clique K (by simp) u hu v hv huv
      · exact cross u hu v hv
      · exact (cross v hv u hu).symm
      · exact hC2.clique K' (by simp) u hu v hv huv
    · exact hC2.clique l (by simp [hl]) u hu v hv huv

/-- Claim D of L8(d): if after `j` rounds the vertex set is partitioned into `n + 1` cliques whose sizes
are multiples of `a`, the process stops within `j + 3n` rounds. -/
theorem runningTime_le_of_cliqueParts {S : Type*} [Fintype S] (F : SimpleGraph S)
    (P : List (List S)) (hP : IsPathBlocks F P) (a : ℕ) (ha : 3 ≤ a)
    (hlen : ∀ l ∈ P, l.length = a) (H : SimpleGraph S) : ∀ (n j : ℕ) (C : List (List S)),
    C.length = n + 1 → IsCliqueParts (FMS1.hProcess F H j) a C →
      FMS1.runningTime F H ≤ j + 3 * n := by
  intro n
  induction n with
  | zero =>
    intro j C hn hC
    obtain ⟨K, rfl⟩ := List.length_eq_one_iff.1 hn
    refine runningTime_le_of_eq_top (top_le_iff.1 fun x y hxy => ?_)
    exact hC.clique K (by simp) x (by simpa using hC.mem x) y (by simpa using hC.mem y) hxy.ne
  | succ n ih =>
    intro j C hn hC
    by_cases hj : FMS1.runningTime F H ≤ j
    · omega
    obtain ⟨x, y, h1, h2⟩ := exists_new_adj (not_le.1 hj)
    obtain ⟨K, hK, hx⟩ := List.mem_flatten.1 (hC.mem x)
    obtain ⟨K', hK', hy⟩ := List.mem_flatten.1 (hC.mem y)
    have hne : K ≠ K' := by
      rintro rfl
      exact h1 (hC.clique K hK x hx y hy h2.ne)
    obtain ⟨R, hR⟩ := exists_perm_cons_cons hK hK' hne
    have hl := hR.length_eq
    simp only [List.length_cons] at hl
    have key := IsCliqueParts.merge F P hP a ha hlen (FMS1.hStep F (FMS1.hProcess F H j)) K K' R
      ((hC.perm hR).mono (le_hStep F _)) x y hx hy h2
    rw [← hProcess_succ, ← hProcess_succ, ← hProcess_succ] at key
    have := ih (j + 1 + 1 + 1) _ (by simp only [List.length_cons]; omega) key
    omega

/-- Linear forests of `c` paths on `a ≥ 3` vertices each. The process of such a graph `F` on the vertex set
of `F` itself, from any graph `H` that contains `F`, stops within `3c - 1` rounds. -/
theorem lem_forest_equal {S : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (hne : P ≠ []) (a : ℕ) (ha : 3 ≤ a)
    (hlen : ∀ l ∈ P, l.length = a) (H : SimpleGraph S) (hH : F ≤ H) :
    FMS1.runningTime F H + 1 ≤ 3 * P.length := by
  have hpos := List.length_pos_iff.2 hne
  have h := runningTime_le_of_cliqueParts F P hP a ha hlen H (P.length - 1) 2 P (by omega)
    ⟨hP.nodup, hP.mem, fun l hl => by rw [hlen l hl], fun l hl =>
      (lem_forest_blocks F P hP H P (List.Perm.refl _) hP.nodup (hP.isChain hH) l hl).2⟩
  omega

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- `m` is a perfect matching of all of `S`, given as a map: every vertex is sent to its partner. -/
def IsMatch {S : Type*} (m : S → S) : Prop :=
  (∀ w, m (m w) = w) ∧ ∀ w, m w ≠ w

/-- The pairs of a perfect matching, on a set `A` closed under it, can be listed. -/
theorem exists_pair_list {S : Type*} [DecidableEq S] {m : S → S} (hm : IsMatch m) :
    ∀ (n : ℕ) (A : Finset S), A.card = n → (∀ w ∈ A, m w ∈ A) →
      ∃ Q : List (List S), Q.flatten.Nodup ∧ (∀ w, w ∈ Q.flatten ↔ w ∈ A) ∧
        ∀ l ∈ Q, ∃ w, l = [w, m w] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hA hcl
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨[], by simp, by simp, by simp⟩
    · have hma := hcl a ha
      have hlt : ((A.erase a).erase (m a)).card < n := by
        rw [← hA]
        exact (Finset.card_le_card (Finset.erase_subset _ _)).trans_lt
          (Finset.card_erase_lt_of_mem ha)
      obtain ⟨Q, h1, h2, h3⟩ := ih _ hlt ((A.erase a).erase (m a)) rfl (by
        intro w hw
        simp only [Finset.mem_erase] at hw ⊢
        refine ⟨fun h => hw.2.1 ?_, fun h => hw.1 ?_, hcl w hw.2.2⟩
        · rw [← hm.1 w, h, hm.1]
        · rw [← h, hm.1])
      refine ⟨[a, m a] :: Q, ?_, ?_, ?_⟩
      · have := hm.2 a
        simp [h1, h2, this.symm]
      · intro w
        simp only [List.flatten_cons, List.mem_append, List.mem_cons, List.not_mem_nil, h2,
          Finset.mem_erase]
        by_cases e1 : w = a
        · simp [e1, ha]
        · by_cases e2 : w = m a
          · simp [e2, hma]
          · simp [e1, e2]
      · intro l hl
        rcases List.mem_cons.1 hl with rfl | hl
        · exact ⟨a, rfl⟩
        · exact h3 l hl

/-- One round for a perfect matching `F`: if some perfect matching of the vertex set contains the pair
`x`, `m x` and all its other pairs are edges of `H`, then `x` and `m x` are adjacent after one round. -/
theorem hStep_adj_of_match {S : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (hlen : ∀ l ∈ P, l.length = 2) (H : SimpleGraph S)
    {m : S → S} (hm : IsMatch m) (x : S)
    (h : ∀ w, w ≠ x → w ≠ m x → H.Adj w (m w)) : (FMS1.hStep F H).Adj x (m x) := by
  classical
  obtain ⟨Q, h1, h2, h3⟩ := exists_pair_list hm _ Finset.univ rfl (by simp)
  have hQ2 : ∀ l ∈ Q, l.length = 2 := by
    intro l hl
    obtain ⟨w, rfl⟩ := h3 l hl
    rfl
  have e1 : Q.map List.length = List.replicate Q.length 2 :=
    List.eq_replicate_iff.2 ⟨by simp, by simpa using hQ2⟩
  have e2 : P.map List.length = List.replicate P.length 2 :=
    List.eq_replicate_iff.2 ⟨by simp, by simpa using hlen⟩
  have e3 : Q.length = P.length := by
    have h4 : Q.flatten.Perm P.flatten :=
      (List.perm_ext_iff_of_nodup h1 hP.nodup).2 fun w => by simp [h2, hP.mem w]
    have h5 := h4.length_eq
    rw [List.length_flatten, List.length_flatten, e1, e2, List.sum_replicate,
      List.sum_replicate, smul_eq_mul, smul_eq_mul] at h5
    omega
  refine lem_forest_step F P hP H x (m x) Q (by rw [e1, e2, e3]) h1 ?_ ?_
  · intro l hl
    obtain ⟨w, rfl⟩ := h3 l hl
    simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
    by_cases hw : w = x
    · exact Or.inr (Or.inl ⟨hw, by rw [hw]⟩)
    · by_cases hw' : w = m x
      · exact Or.inr (Or.inr ⟨hw', by rw [hw', hm.1]⟩)
      · exact Or.inl (h w hw hw')
  · obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 ((h2 x).2 (Finset.mem_univ x))
    obtain ⟨w, rfl⟩ := h3 l hl
    refine ⟨_, hl, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inl ⟨[], [], by simp⟩
    · rw [hm.1]
      exact Or.inr ⟨[], [], by simp⟩

/-- The matching `m` with the names of `a` and `b` exchanged. -/
def conj {S : Type*} [DecidableEq S] (m : S → S) (a b : S) (w : S) : S :=
  Equiv.swap a b (m (Equiv.swap a b w))

theorem IsMatch.conj {S : Type*} [DecidableEq S] {m : S → S} (hm : IsMatch m) (a b : S) :
    IsMatch (conj m a b) := by
  refine ⟨fun w => by simp [EveryCaterpillar.conj, hm.1], fun w h => hm.2 (Equiv.swap a b w) ?_⟩
  have := congrArg (Equiv.swap a b) h
  simpa [EveryCaterpillar.conj] using this

/-- Switching: a perfect matching of `H` contains the pairs `p`, `m p` and `r`, `m r`. If `pr` is an
edge, then `m p` and `m r` are adjacent after one round. -/
theorem hStep_adj_of_switch {S : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (hlen : ∀ l ∈ P, l.length = 2) (H : SimpleGraph S)
    {m : S → S} (hm : IsMatch m) (hH : ∀ w, H.Adj w (m w)) {p r : S} (hpr : H.Adj p r)
    (hne : r ≠ m p) : (FMS1.hStep F H).Adj (m p) (m r) := by
  classical
  have hp := hm.2 p
  have hr := hm.2 r
  have h1 : m r ≠ p := fun h => hne (by rw [← h, hm.1])
  have h2 : m r ≠ m p := fun h => hpr.ne (by rw [← hm.1 p, ← h, hm.1])
  -- the new matching: exchange `m p` and `r`
  have c1 : conj m (m p) r (m p) = m r := by
    rw [conj, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2 hr]
  have key := hStep_adj_of_match F P hP hlen H (hm.conj (m p) r) (m p) ?_
  · rwa [c1] at key
  · rw [c1]
    intro w w1 w2
    by_cases e1 : w = r
    · subst e1
      rw [conj, Equiv.swap_apply_right, hm.1, Equiv.swap_apply_of_ne_of_ne hp.symm hpr.ne]
      exact hpr.symm
    · rw [conj, Equiv.swap_apply_of_ne_of_ne w1 e1]
      by_cases e2 : w = p
      · subst e2
        rw [Equiv.swap_apply_left]
        exact hpr
      · rw [Equiv.swap_apply_of_ne_of_ne]
        · exact hH w
        · exact fun h => e2 (by rw [← hm.1 w, h, hm.1])
        · exact fun h => w2 (by rw [← h, hm.1])

/-- The vertex set is partitioned into classes (the values of `κ`), each with two sides (the values of
`σ`) that are matched by `m`. All pairs between the two sides of a class are edges, and a class not
listed in `B` is a clique. -/
structure IsSplit {S ι : Type*} (H : SimpleGraph S) (m : S → S) (κ : S → ι) (σ : S → Bool)
    (B : Finset ι) : Prop where
  isMatch : IsMatch m
  cls : ∀ w, κ (m w) = κ w
  side : ∀ w, σ (m w) = !σ w
  cross : ∀ u v, κ u = κ v → σ u ≠ σ v → H.Adj u v
  full : ∀ u v, κ u = κ v → u ≠ v → κ u ∉ B → H.Adj u v

theorem IsSplit.adj {S ι : Type*} {H : SimpleGraph S} {m : S → S} {κ : S → ι} {σ : S → Bool}
    {B : Finset ι} (h : IsSplit H m κ σ B) (w : S) : H.Adj w (m w) :=
  h.cross _ _ (h.cls w).symm (by rw [h.side]; cases σ w <;> simp)

theorem IsSplit.mono {S ι : Type*} {H H' : SimpleGraph S} {m : S → S} {κ : S → ι} {σ : S → Bool}
    {B : Finset ι} (h : IsSplit H m κ σ B) (hH : H ≤ H') : IsSplit H' m κ σ B :=
  ⟨h.isMatch, h.cls, h.side, fun u v h1 h2 => hH (h.cross u v h1 h2),
    fun u v h1 h2 h3 => hH (h.full u v h1 h2 h3)⟩

/-- Exchanging two vertices on the same side of the same class keeps the partition. -/
theorem IsSplit.conj {S ι : Type*} [DecidableEq S] {H : SimpleGraph S} {m : S → S} {κ : S → ι}
    {σ : S → Bool} {B : Finset ι} (h : IsSplit H m κ σ B) {a b : S} (h1 : κ a = κ b)
    (h2 : σ a = σ b) : IsSplit H (conj m a b) κ σ B := by
  have e1 : ∀ w, κ (Equiv.swap a b w) = κ w := by
    intro w
    rw [Equiv.swap_apply_def]
    split_ifs with h3 h4
    · rw [h3, h1]
    · rw [h4, h1]
    · rfl
  have e2 : ∀ w, σ (Equiv.swap a b w) = σ w := by
    intro w
    rw [Equiv.swap_apply_def]
    split_ifs with h3 h4
    · rw [h3, h2]
    · rw [h4, h2]
    · rfl
  exact ⟨h.isMatch.conj a b, fun w => by rw [EveryCaterpillar.conj, e1, h.cls, e1],
    fun w => by rw [EveryCaterpillar.conj, e2, h.side, e2], h.cross, h.full⟩

/-- The matching can be chosen to contain two given disjoint pairs, each between the two sides of a
class. -/
theorem IsSplit.exists_match {S ι : Type*} {H : SimpleGraph S} {m : S → S} {κ : S → ι}
    {σ : S → Bool} {B : Finset ι} (h : IsSplit H m κ σ B) {p q r t : S}
    (hpq : κ p = κ q) (hpq' : σ p ≠ σ q) (hrt : κ r = κ t) (hrt' : σ r ≠ σ t)
    (h1 : p ≠ r) (h2 : p ≠ t) (h3 : q ≠ r) (h4 : q ≠ t) :
    ∃ m', IsSplit H m' κ σ B ∧ m' p = q ∧ m' r = t := by
  classical
  have hb : ∀ {a b : Bool}, a ≠ b → (!a) = b := by decide
  have s1 : IsSplit H (EveryCaterpillar.conj m (m p) q) κ σ B :=
    h.conj (by rw [h.cls, hpq]) (by rw [h.side, hb hpq'])
  have e1 : EveryCaterpillar.conj m (m p) q p = q := by
    rw [EveryCaterpillar.conj, Equiv.swap_apply_of_ne_of_ne (h.isMatch.2 p).symm
      (fun e => hpq' (by rw [← e])), Equiv.swap_apply_left]
  generalize EveryCaterpillar.conj m (m p) q = n at s1 e1
  refine ⟨EveryCaterpillar.conj n (n r) t,
    s1.conj (by rw [s1.cls, hrt]) (by rw [s1.side, hb hrt']), ?_, ?_⟩
  · have a1 : p ≠ n r := fun e => h3 (by rw [← e1, e, s1.isMatch.1])
    have a2 : q ≠ n r := fun e => h1 (by rw [← s1.isMatch.1 p, e1, e, s1.isMatch.1])
    rw [EveryCaterpillar.conj, Equiv.swap_apply_of_ne_of_ne a1 h2, e1,
      Equiv.swap_apply_of_ne_of_ne a2 h4]
  · rw [EveryCaterpillar.conj, Equiv.swap_apply_of_ne_of_ne (s1.isMatch.2 r).symm
      (fun e => hrt' (by rw [← e])), Equiv.swap_apply_left]

/-- An edge between two sides that are not the two sides of one class gives, after one round, all pairs
between the opposite sides. -/
theorem IsSplit.spread {S ι : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (hlen : ∀ l ∈ P, l.length = 2) {H : SimpleGraph S} {m : S → S}
    {κ : S → ι} {σ : S → Bool} {B : Finset ι} (h : IsSplit H m κ σ B) {x' y' : S}
    (hxy : H.Adj x' y') (hno : κ x' = κ y' → σ x' = σ y') {x y : S} (hx : κ x = κ x')
    (hx' : σ x ≠ σ x') (hy : κ y = κ y') (hy' : σ y ≠ σ y') (hne : x ≠ y) :
    (FMS1.hStep F H).Adj x y := by
  have a1 : x' ≠ y := by
    rintro rfl
    exact hy' (hno hy)
  have a2 : x ≠ y' := by
    rintro rfl
    exact hx' (hno hx.symm).symm
  obtain ⟨n, hn, e1, e2⟩ := h.exists_match hx.symm hx'.symm hy.symm hy'.symm hxy.ne a1 a2 hne
  have := hStep_adj_of_switch F P hP hlen H hn.isMatch hn.adj hxy (by rw [e1]; exact a2.symm)
  rwa [e1, e2] at this

/-- The same edge gives, after two rounds, all pairs between its own two sides. -/
theorem IsSplit.spread_two {S ι : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (hlen : ∀ l ∈ P, l.length = 2) {H : SimpleGraph S} {m : S → S}
    {κ : S → ι} {σ : S → Bool} {B : Finset ι} (h : IsSplit H m κ σ B) {x' y' : S}
    (hxy : H.Adj x' y') (hno : κ x' = κ y' → σ x' = σ y') {x y : S} (hx : κ x = κ x')
    (hx' : σ x = σ x') (hy : κ y = κ y') (hy' : σ y = σ y') (hne : x ≠ y) :
    (FMS1.hStep F (FMS1.hStep F H)).Adj x y := by
  have h1 : (FMS1.hStep F H).Adj (m x) (m y) := by
    refine h.spread F P hP hlen hxy hno (by rw [h.cls, hx]) ?_ (by rw [h.cls, hy]) ?_ ?_
    · rw [h.side, hx']; cases σ x' <;> simp
    · rw [h.side, hy']; cases σ y' <;> simp
    · exact fun e => hne (by rw [← h.isMatch.1 x, e, h.isMatch.1])
  have h' := h.mono (le_hStep F H)
  have := hStep_adj_of_switch F P hP hlen _ h'.isMatch h'.adj h1 (by
    rw [h.isMatch.1]
    intro e
    have e3 : κ x = κ y := by rw [← e, h.cls]
    have e4 := h.side y
    rw [e, hx', hy', hno (by rw [← hx, e3, hy])] at e4
    revert e4
    cases σ y' <;> simp)
  rwa [h.isMatch.1, h.isMatch.1] at this

/-- Progress: an edge that is not explained by the partition into classes gives, two rounds later, a
partition with a smaller value of `2 * (number of classes) + (number of classes listed in B)`. -/
theorem IsSplit.progress {S ι : Type*} [Fintype S] [DecidableEq ι] (F : SimpleGraph S)
    (P : List (List S)) (hP : IsPathBlocks F P) (hlen : ∀ l ∈ P, l.length = 2) {H : SimpleGraph S}
    {m : S → S} {κ : S → ι} {σ : S → Bool} {B : Finset ι} (h : IsSplit H m κ σ B) {x' y' : S}
    (hxy : H.Adj x' y') (hno : κ x' = κ y' → σ x' = σ y') (hB : κ x' = κ y' → κ x' ∈ B) :
    ∃ (κ' : S → ι) (σ' : S → Bool) (B' : Finset ι),
      IsSplit (FMS1.hStep F (FMS1.hStep F H)) m κ' σ' B' ∧
      2 * (Finset.univ.image κ').card + B'.card + 1 ≤ 2 * (Finset.univ.image κ).card + B.card := by
  have hle : FMS1.hStep F H ≤ FMS1.hStep F (FMS1.hStep F H) := le_hStep F _
  have h2 := h.mono ((le_hStep F H).trans hle)
  have hb : ∀ {a b c : Bool}, a ≠ b → c ≠ b → a = c := by decide
  by_cases hk : κ x' = κ y'
  · refine ⟨κ, σ, B.erase (κ x'), ⟨h.isMatch, h.cls, h.side, h2.cross, ?_⟩, ?_⟩
    · intro u v huv hne hu
      by_cases e1 : κ u = κ x'
      · by_cases e2 : σ u = σ v
        · by_cases e3 : σ u = σ x'
          · exact h.spread_two F P hP hlen hxy hno e1 e3 (by rw [← huv, e1, hk])
              (by rw [← e2, e3, hno hk]) hne
          · exact hle (h.spread F P hP hlen hxy hno e1 e3 (by rw [← huv, e1, hk])
              (by rw [← e2, ← hno hk]; exact e3) hne)
        · exact h2.cross u v huv e2
      · exact h2.full u v huv hne fun hu' => hu (Finset.mem_erase.2 ⟨e1, hu'⟩)
    · have := Finset.card_erase_add_one (hB hk)
      omega
  · -- all pairs between the two classes, on the sides given by the edge
    have hc : ∀ u v, κ u = κ x' → κ v = κ y' → ((σ u = σ x') ↔ (σ v = σ y')) →
        (FMS1.hStep F (FMS1.hStep F H)).Adj u v := by
      intro u v hu hv hs
      have hne : u ≠ v := fun e => hk (by rw [← hu, e, hv])
      by_cases e : σ u = σ x'
      · exact h.spread_two F P hP hlen hxy hno hu e hv (hs.1 e) hne
      · exact hle (h.spread F P hP hlen hxy hno hu e hv (fun e' => e (hs.2 e')) hne)
    have hb1 : ∀ a b c d : Bool, a ≠ xor b (c == d) → (a = c ↔ b = d) := by decide
    refine ⟨fun w => if κ w = κ y' then κ x' else κ w,
      fun w => if κ w = κ y' then xor (σ w) (σ x' == σ y') else σ w, insert (κ x') B,
      ⟨h.isMatch, fun w => by simp only [h.cls], fun w => ?_, ?_, ?_⟩, ?_⟩
    · simp only [h.cls, h.side]
      split_ifs <;> simp
    · intro u v h3 h4
      by_cases hu : κ u = κ y' <;> by_cases hv : κ v = κ y' <;>
        simp only [hu, hv, if_true, if_false] at h3 h4
      · exact h2.cross u v (hu.trans hv.symm) fun e => h4 (by rw [e])
      · exact (hc v u h3.symm hu (hb1 _ _ _ _ h4.symm)).symm
      · exact hc u v h3 hv (hb1 _ _ _ _ h4)
      · exact h2.cross u v h3 h4
    · intro u v h3 hne h4
      by_cases hu : κ u = κ y'
      · simp [hu] at h4
      · by_cases hv : κ v = κ y'
        · simp only [hu, hv, if_true, if_false] at h3 h4
          simp [h3] at h4
        · simp only [hu, hv, if_false] at h3 h4
          exact h2.full u v h3 hne fun h5 => h4 (Finset.mem_insert_of_mem h5)
    · have h5 : (Finset.univ.image fun w => if κ w = κ y' then κ x' else κ w) ⊆
          (Finset.univ.image κ).erase (κ y') := by
        intro i hi
        obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hi
        refine Finset.mem_erase.2 ⟨?_, ?_⟩
        · split_ifs with h6
          · exact hk
          · exact h6
        · split_ifs
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have h6 := Finset.card_le_card h5
      have h7 := Finset.card_erase_add_one
        (Finset.mem_image_of_mem κ (Finset.mem_univ y'))
      have h8 := Finset.card_insert_le (κ x') B
      omega

/-- Claim E: with `g` classes, `h` of them listed in `B`, at time `j`, the process stops within
`3 (2g + h - 2)` further rounds. -/
theorem runningTime_le_of_isSplit {S ι : Type*} [Fintype S] [Nonempty S] [DecidableEq ι]
    (F : SimpleGraph S) (P : List (List S)) (hP : IsPathBlocks F P)
    (hlen : ∀ l ∈ P, l.length = 2) (H : SimpleGraph S) (m : S → S) :
    ∀ (n j : ℕ) (κ : S → ι) (σ : S → Bool) (B : Finset ι),
      IsSplit (FMS1.hProcess F H j) m κ σ B →
      2 * (Finset.univ.image κ).card + B.card ≤ n + 2 → FMS1.runningTime F H ≤ j + 3 * n := by
  intro n
  induction n with
  | zero =>
    intro j κ σ B h hn
    by_contra hj
    obtain ⟨x, y, hxy, hs⟩ := exists_new_adj (show j < FMS1.runningTime F H by omega)
    obtain ⟨κ', σ', B', -, h2⟩ := (h.mono (le_hStep F _)).progress F P hP hlen hs
      (fun e => by_contra fun e' => hxy (h.cross x y e e'))
      (fun e => by_contra fun e' => hxy (h.full x y e hs.ne e'))
    have : 0 < (Finset.univ.image κ').card :=
      Finset.card_pos.2 (Finset.univ_nonempty.image _)
    omega
  | succ n ih =>
    intro j κ σ B h hn
    by_cases hj : FMS1.runningTime F H ≤ j
    · omega
    obtain ⟨x, y, hxy, hs⟩ := exists_new_adj (not_le.1 hj)
    obtain ⟨κ', σ', B', h1, h2⟩ := (h.mono (le_hStep F _)).progress F P hP hlen hs
      (fun e => by_contra fun e' => hxy (h.cross x y e e'))
      (fun e => by_contra fun e' => hxy (h.full x y e hs.ne e'))
    rw [← hProcess_succ, ← hProcess_succ, ← hProcess_succ] at h1
    have := ih (j + 1 + 1 + 1) κ' σ' B' h1 (by omega)
    omega

/-- Perfect matchings. If `F` consists of `c ≥ 1` disjoint edges and has no other vertices, then the
`F`-process on the vertex set of `F` itself, from any graph `H` that contains `F`, stops within
`6c - 6` rounds. -/
theorem lem_forest_matching {S : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (hne : P ≠ []) (hlen : ∀ l ∈ P, l.length = 2)
    (H : SimpleGraph S) (hH : F ≤ H) :
    FMS1.runningTime F H + 6 ≤ 6 * P.length := by
  classical
  -- the class of a vertex is its list, the side tells whether it is the first entry
  have h0 : ∀ w, ∃ l ∈ P, w ∈ l := fun w => List.mem_flatten.1 (hP.mem w)
  choose κ hκP hκ using h0
  have hdisj := (List.nodup_flatten.1 hP.nodup).2
  have huniq : ∀ l ∈ P, ∀ w ∈ l, κ w = l := by
    intro l hl w hw
    by_contra hne'
    have hs : Std.Symm (fun a b : List S => List.Disjoint a b) := ⟨fun _ _ h => h.symm⟩
    exact hdisj.forall (hκP w) hl hne' (hκ w) hw
  let σ : S → Bool := fun w => decide ((κ w).head? = some w)
  have hpair : ∀ w, ∃ a b, a ≠ b ∧ κ w = [a, b] ∧ κ a = [a, b] ∧ κ b = [a, b] ∧
      σ a = true ∧ σ b = false ∧ (w = a ∨ w = b) := by
    intro w
    obtain ⟨a, b, hab⟩ := List.length_eq_two.1 (hlen _ (hκP w))
    have hl : [a, b] ∈ P := hab ▸ hκP w
    have h1 := (List.nodup_flatten.1 hP.nodup).1 _ hl
    have ha : κ a = [a, b] := huniq _ hl a (by simp)
    have hb : κ b = [a, b] := huniq _ hl b (by simp)
    have hne' : a ≠ b := by simpa using h1
    have hw := hκ w
    rw [hab] at hw
    exact ⟨a, b, hne', hab, ha, hb, by simp [σ, ha], by simp [σ, hb, hne'], by simpa using hw⟩
  have hex : ∀ w, ∃ v, κ v = κ w ∧ σ v = !σ w := by
    intro w
    obtain ⟨a, b, -, h1, h2, h3, h4, h5, rfl | rfl⟩ := hpair w
    · exact ⟨b, h3.trans h1.symm, by rw [h4, h5]; rfl⟩
    · exact ⟨a, h2.trans h1.symm, by rw [h4, h5]; rfl⟩
  have hinj : ∀ u v, κ u = κ v → σ u = σ v → u = v := by
    intro u v h1 h2
    obtain ⟨a, b, -, h3, -, -, h4, h5, hu⟩ := hpair u
    obtain ⟨c, d, -, h6, -, -, h7, h8, hv⟩ := hpair v
    rw [h3, h6] at h1
    simp only [List.cons.injEq, and_true] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
  choose m hm1 hm2 using hex
  have hadj : ∀ u v, κ u = κ v → u ≠ v → H.Adj u v := by
    intro u v h1 h2
    obtain ⟨a, b, -, h3, -, -, -, -, hu⟩ := hpair u
    have hv := hκ v
    rw [← h1, h3] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    refine hH ((hP.adj_iff u v).2 ⟨[a, b], h3 ▸ hκP u, ?_⟩)
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl h2
    · exact Or.inl (List.infix_refl _)
    · exact Or.inr (List.infix_refl _)
    · exact absurd rfl h2
  have hsplit : IsSplit (FMS1.hProcess F H 0) m κ σ ∅ := by
    refine ⟨⟨fun w => hinj _ _ (by rw [hm1, hm1]) (by rw [hm2, hm2, Bool.not_not]), ?_⟩,
      hm1, hm2, fun u v h1 h2 => hadj u v h1 fun e => h2 (by rw [e]),
      fun u v h1 h2 _ => hadj u v h1 h2⟩
    intro w e
    have := hm2 w
    rw [e] at this
    revert this
    cases σ w <;> simp
  have hpos : 0 < P.length := List.length_pos_iff.2 hne
  haveI : Nonempty S := by
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil P hne
    obtain ⟨a, -⟩ := List.exists_mem_of_ne_nil l (hP.ne_nil l hl)
    exact ⟨a⟩
  have hcard : (Finset.univ.image κ).card ≤ P.length := by
    refine (Finset.card_le_card (t := P.toFinset) ?_).trans (List.toFinset_card_le P)
    intro l hl
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hl
    exact List.mem_toFinset.2 (hκP w)
  have := runningTime_le_of_isSplit F P hP hlen H m (2 * P.length - 2) 0 κ σ ∅ hsplit
    (by rw [Finset.card_empty]; omega)
  omega

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- The lengths of the listed paths add up to the number of vertices. -/
theorem IsPathBlocks.sum_length {S : Type*} [Fintype S] {F : SimpleGraph S} {P : List (List S)}
    (hP : IsPathBlocks F P) : (P.map List.length).sum = Fintype.card S := by
  classical
  rw [← List.length_flatten, ← List.toFinset_card_of_nodup hP.nodup, ← Finset.card_univ]
  congr 1
  ext v
  simpa using hP.mem v

/-- A listed path with at least two vertices gives an edge. -/
theorem IsPathBlocks.exists_adj {S : Type*} {F : SimpleGraph S} {P : List (List S)}
    (hP : IsPathBlocks F P) {l : List S} (hl : l ∈ P) (h : 2 ≤ l.length) : ∃ u v, F.Adj u v := by
  match l, h with
  | u :: v :: t, _ => exact ⟨u, v, (hP.adj_iff u v).2 ⟨_, hl, Or.inl ⟨[], t, by simp⟩⟩⟩

/-- An edge lies in a listed path with at least two vertices. -/
theorem IsPathBlocks.exists_two_le {S : Type*} {F : SimpleGraph S} {P : List (List S)}
    (hP : IsPathBlocks F P) {u v : S} (h : F.Adj u v) : ∃ l ∈ P, 2 ≤ l.length := by
  obtain ⟨l, hl, h | h⟩ := (hP.adj_iff u v).1 h
  · exact ⟨l, hl, by simpa using h.length_le⟩
  · exact ⟨l, hl, by simpa using h.length_le⟩

/-- The number of rounds of a linear forest `F` on its own vertex set, from any graph `H` that contains
`F`. With `s ≥ 2` vertices and `e` edges it is at most `e + 3s - 6`. If `F` has an edge and an isolated
vertex, it is at most 4. -/
theorem lem_forest_rounds {S : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (H : SimpleGraph S) (hH : F ≤ H) :
    (2 ≤ Fintype.card S → FMS1.runningTime F H + 6 ≤ F.edgeSet.ncard + 3 * Fintype.card S) ∧
    ((∃ u v, F.Adj u v) → (∃ w, ∀ v, ¬ F.Adj w v) → FMS1.runningTime F H ≤ 4) := by
  constructor
  · intro hs
    by_cases hne : ∃ l ∈ P, ∃ l' ∈ P, l.length ≠ l'.length
    · have h4 := runningTime_le_of_eq_top (lem_forest_unequal F P hP hne H hH)
      obtain ⟨l, hl, l', hl', hd⟩ := hne
      have p1 := List.length_pos_of_ne_nil (hP.ne_nil l hl)
      have p2 := List.length_pos_of_ne_nil (hP.ne_nil l' hl')
      have h3 : 3 ≤ Fintype.card S := by
        obtain ⟨m, hm⟩ := exists_perm_cons_cons hl hl' (fun e => hd (by rw [e]))
        rw [← hP.sum_length, (hm.map List.length).sum_eq]
        simp only [List.map_cons, List.sum_cons]
        omega
      have he : 0 < F.edgeSet.ncard := by
        have : ∃ u v, F.Adj u v := by
          rcases Nat.lt_or_ge l.length 2 with h | h
          · exact hP.exists_adj hl' (by omega)
          · exact hP.exists_adj hl h
        obtain ⟨u, v, h⟩ := this
        exact (Set.ncard_pos (Set.toFinite _)).2 ⟨s(u, v), h⟩
      omega
    · push Not at hne
      have hP0 : P ≠ [] := by
        rintro rfl
        have := hP.sum_length
        simp at this
        omega
      obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil P hP0
      have hall : ∀ m ∈ P, m.length = l.length := fun m hm => hne m hm l hl
      have hsum : P.length * l.length = Fintype.card S := by
        rw [← hP.sum_length, List.eq_replicate_of_mem (a := l.length) (l := P.map List.length)
          (by simpa using hall)]
        simp
      have p1 := List.length_pos_of_ne_nil (hP.ne_nil l hl)
      have hc := List.length_pos_of_ne_nil hP0
      rcases Nat.lt_or_ge l.length 3 with h | h
      · rcases Nat.lt_or_ge l.length 2 with h' | h'
        · have hF : F = ⊥ := by
            refine eq_bot_iff.2 fun u v huv => ?_
            obtain ⟨m, hm, h2⟩ := hP.exists_two_le huv
            have := hall m hm
            omega
          subst hF
          rw [runningTime_bot]
          omega
        · have h2 : l.length = 2 := by omega
          have := lem_forest_matching F P hP hP0 (fun m hm => (hall m hm).trans h2) H hH
          rw [h2] at hsum
          omega
      · have := lem_forest_equal F P hP hP0 l.length h hall H hH
        have : P.length * 3 ≤ P.length * l.length := Nat.mul_le_mul_left _ h
        omega
  · rintro ⟨u, v, huv⟩ ⟨w, hw⟩
    obtain ⟨l, hl, h2⟩ := hP.exists_two_le huv
    obtain ⟨m, hm, hwm⟩ := List.mem_flatten.1 (hP.mem w)
    refine runningTime_le_of_eq_top (lem_forest_unequal F P hP ⟨l, hl, m, hm, ?_⟩ H hH)
    intro e
    obtain ⟨A, C, rfl⟩ := List.append_of_mem hwm
    rcases C with _ | ⟨c, C⟩
    · rcases List.eq_nil_or_concat A with rfl | ⟨A, c, rfl⟩
      · simp at e; omega
      · exact hw c ((hP.adj_iff w c).2 ⟨_, hm, Or.inr ⟨A, [], by simp⟩⟩)
    · exact hw c ((hP.adj_iff w c).2 ⟨_, hm, Or.inl ⟨A, C, by simp⟩⟩)

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

variable {V W : Type*}

/-- An outside vertex of full degree keeps full degree when edges are added. -/
theorem IsFullOutside.mono {U : Finset W} {φ : W → V} {G G' : SimpleGraph V} {z : V}
    (h : IsFullOutside U φ G z) (hG : G ≤ G') : IsFullOutside U φ G' z :=
  ⟨h.1, fun w hw => hG (h.2 w hw)⟩

/-- A framed graph is complete once `φ(U)` is a clique and every two different outside vertices are
adjacent. -/
theorem IsFrame.eq_top {T : SimpleGraph W} {U : Finset W} {φ : W → V} {G : SimpleGraph V}
    (h : IsFrame T U φ G) (h1 : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → G.Adj (φ a) (φ b))
    (h2 : ∀ v w, v ∉ φ '' (U : Set W) → w ∉ φ '' (U : Set W) → v ≠ w → G.Adj v w) : G = ⊤ := by
  refine top_le_iff.1 fun v w hvw => ?_
  have hne : v ≠ w := hvw.ne
  by_cases hv : v ∈ φ '' (U : Set W) <;> by_cases hw : w ∈ φ '' (U : Set W)
  · obtain ⟨a, ha, rfl⟩ := hv
    obtain ⟨b, hb, rfl⟩ := hw
    exact h1 a ha b hb fun e => hne (by rw [e])
  · obtain ⟨a, ha, rfl⟩ := hv
    exact h.outer a ha w hw
  · obtain ⟨b, hb, rfl⟩ := hw
    exact (h.outer b hb v hv).symm
  · exact h2 v w hv hw hne

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- One round of the `T[U]`-process, transported by a frame `φ`, is contained in one round of the
`T`-process: a copy of `T[U]` is extended by vertices outside `φ(U)`. -/
theorem hStep_induce_le_comap {V W : Type*} [Fintype V] [Fintype W] {T : SimpleGraph W}
    {U : Finset W} (hU : T.IsVertexCover (U : Set W)) (hn : Fintype.card W ≤ Fintype.card V)
    {φ : W → V} {G : SimpleGraph V} (hφ : IsFrame T U φ G) :
    FMS1.hStep (T.induce (U : Set W)) (G.comap fun u : (U : Set W) => φ u) ≤
      (FMS1.hStep T G).comap fun u : (U : Set W) => φ u := by
  classical
  intro x y hxy
  by_cases hG : (G.comap fun u : (U : Set W) => φ u).Adj x y
  · exact le_hStep T G hG
  obtain ⟨f, hf, hadj, a, b, hab, ha, hb⟩ := (hStep_adj_iff_copy _ _ hxy.ne hG).1 hxy
  obtain ⟨ψ, hinj, hA, hB⟩ := exists_extend U
    (fun w => if h : w ∈ U then φ (f ⟨w, h⟩) else φ w) (Finset.univ \ U.image φ)
    (by
      intro c hc d hd hcd
      have hc' : c ∈ U := hc
      have hd' : d ∈ U := hd
      simp only [hc', hd', dite_true] at hcd
      exact congrArg Subtype.val (hf (Subtype.ext (hφ.injective hcd))))
    (by
      intro c hc
      simp only [hc, dite_true, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      exact Finset.mem_image_of_mem φ (f ⟨c, hc⟩).2)
    (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_image_of_injective _ hφ.injective, Finset.card_univ]
      omega)
  have hA' : ∀ c (hc : c ∈ U), ψ c = φ (f ⟨c, hc⟩) := fun c hc => by rw [hA c hc]; simp [hc]
  have hout : ∀ c ∈ U, ∀ d, d ∉ U → G.Adj (ψ c) (ψ d) := by
    intro c hc d hd
    rw [hA' c hc]
    refine hφ.outer _ (f ⟨c, hc⟩).2 _ ?_
    rintro ⟨u, hu, he⟩
    exact (Finset.mem_sdiff.1 (hB d hd)).2 (he ▸ Finset.mem_image_of_mem φ hu)
  refine IsCopyThrough.hStep_adj (ψ := ψ) ⟨hinj, fun c d hcd => ?_, a, b, hab, ?_, ?_⟩
  · by_cases hc : c ∈ U
    · by_cases hd : d ∈ U
      · rw [hA' c hc, hA' d hd]
        rcases hadj ⟨c, hc⟩ ⟨d, hd⟩ hcd with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨by rw [h1], by rw [h2]⟩)
        · exact Or.inr (Or.inr ⟨by rw [h1], by rw [h2]⟩)
      · exact Or.inl (hout c hc d hd)
    · have hd : d ∈ U := (hU hcd).resolve_left hc
      exact Or.inl (hout d hd c hc).symm
  · rw [hA' a a.2, ← ha]
  · rw [hA' b b.2, ← hb]

/-- A pair that is no edge of `G`, with a copy `ψ` of `T` through it for which `ψ(U) = φ(U)`, lies
inside `φ(U)` and is added by the transported round of the `T[U]`-process. -/
theorem exists_hStep_induce_of_copy {V W : Type*} [Fintype W] {T : SimpleGraph W}
    {U : Finset W} (hU : T.IsVertexCover (U : Set W))
    {φ : W → V} {G : SimpleGraph V} (hφ : IsFrame T U φ G) {x y : V} (hxy : ¬ G.Adj x y)
    {ψ : W → V} (hψ : IsCopyThrough T G x y ψ) (him : ψ '' (U : Set W) = φ '' (U : Set W)) :
    ∃ u v : (U : Set W), φ u = x ∧ φ v = y ∧
      (FMS1.hStep (T.induce (U : Set W)) (G.comap fun u : (U : Set W) => φ u)).Adj u v := by
  obtain ⟨hinj, hadj, a, b, hab, ha, hb⟩ := hψ
  have hmem : ∀ c, ψ c ∈ φ '' (U : Set W) → c ∈ U := by
    intro c hc
    rw [← him] at hc
    obtain ⟨d, hd, he⟩ := hc
    exact hinj he ▸ hd
  have haU : a ∈ U := by
    by_contra h
    have hbU : b ∈ U := (hU hab).resolve_left h
    obtain ⟨v, hv, he⟩ : ψ b ∈ φ '' (U : Set W) := him ▸ Set.mem_image_of_mem ψ hbU
    have := hφ.outer v hv (ψ a) fun h' => h (hmem a h')
    rw [he, ha, hb] at this
    exact hxy this.symm
  have hbU : b ∈ U := by
    by_contra h
    obtain ⟨v, hv, he⟩ : ψ a ∈ φ '' (U : Set W) := him ▸ Set.mem_image_of_mem ψ haU
    have := hφ.outer v hv (ψ b) fun h' => h (hmem b h')
    rw [he, ha, hb] at this
    exact hxy this
  have hex : ∀ c : (U : Set W), ∃ d : (U : Set W), φ d = ψ c := by
    intro c
    obtain ⟨d, hd, he⟩ : ψ c ∈ φ '' (U : Set W) := him ▸ Set.mem_image_of_mem ψ c.2
    exact ⟨⟨d, hd⟩, he⟩
  choose f hf using hex
  refine ⟨f ⟨a, haU⟩, f ⟨b, hbU⟩, (hf _).trans ha, (hf _).trans hb, ?_⟩
  have hback : ∀ c d : (U : Set W), ψ c = ψ d → f c = f d := fun c d h =>
    Subtype.ext (hφ.injective ((hf c).trans (h.trans (hf d).symm)))
  refine IsCopyThrough.hStep_adj (ψ := f) ⟨fun c d hcd => ?_, fun c d hcd => ?_,
    ⟨a, haU⟩, ⟨b, hbU⟩, hab, rfl, rfl⟩
  · exact Subtype.ext (hinj ((hf c).symm.trans ((congrArg (fun u => φ u.1) hcd).trans (hf d))))
  · rcases hadj c d hcd with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      show G.Adj (φ (f c)) (φ (f d))
      rw [hf, hf]
      exact h
    · exact Or.inr (Or.inl ⟨hback _ _ (h1.trans ha.symm), hback _ _ (h2.trans hb.symm)⟩)
    · exact Or.inr (Or.inr ⟨hback _ _ (h1.trans hb.symm), hback _ _ (h2.trans ha.symm)⟩)

/-- Rounds that only use the cover. Let `U` be a vertex cover of `T`, framed by `φ` in `G_{j₀}`, where
`G_i` is the `T`-process from `G`, on a host with at least as many vertices as `T`. Suppose the process
of the induced graph `T[U]`, on its own vertex set `U` and from any start graph that contains `T[U]`,
stops within `M` rounds. Then among the rounds `j₀, ..., j₀ + M` of the `T`-process there is one that
changes nothing, or that adds a pair with a copy `ψ` through it for which `ψ(U)` is not `φ(U)`. -/
theorem lem_cover_rounds {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W) (U : Finset W)
    (hU : T.IsVertexCover (U : Set W)) (hn : Fintype.card W ≤ Fintype.card V) (φ : W → V)
    (G : SimpleGraph V) (j₀ : ℕ) (hφ : IsFrame T U φ (FMS1.hProcess T G j₀)) (M : ℕ)
    (hM : ∀ H : SimpleGraph (U : Set W), T.induce (U : Set W) ≤ H →
      FMS1.runningTime (T.induce (U : Set W)) H ≤ M) :
    ∃ j, j₀ ≤ j ∧ j ≤ j₀ + M ∧
      (FMS1.hProcess T G j = FMS1.hProcess T G (j + 1) ∨
        ∃ x y ψ, x ≠ y ∧ ¬ (FMS1.hProcess T G j).Adj x y ∧
          IsCopyThrough T (FMS1.hProcess T G j) x y ψ ∧
          ψ '' (U : Set W) ≠ φ '' (U : Set W)) := by
  by_contra hno
  push Not at hno
  have hfr : ∀ i, IsFrame T U φ (FMS1.hProcess T G (j₀ + i)) := fun i =>
    hφ.mono (hProcess_monotone T G (Nat.le_add_right _ _))
  -- the transported graphs are the `T[U]`-process
  have hproc : ∀ i, i ≤ M + 1 →
      FMS1.hProcess (T.induce (U : Set W))
        ((FMS1.hProcess T G j₀).comap fun u : (U : Set W) => φ u) i =
      (FMS1.hProcess T G (j₀ + i)).comap fun u : (U : Set W) => φ u := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [hProcess_succ, ih (by omega), ← Nat.add_assoc, hProcess_succ]
      refine le_antisymm (hStep_induce_le_comap hU hn (hfr i)) fun u v huv => ?_
      by_cases hG : (FMS1.hProcess T G (j₀ + i)).Adj (φ u) (φ v)
      · exact le_hStep _ _ hG
      have huv' : (FMS1.hStep T (FMS1.hProcess T G (j₀ + i))).Adj (φ u) (φ v) := huv
      have hne : φ u ≠ φ v := huv'.ne
      obtain ⟨ψ, hψ⟩ := (hStep_adj_iff_copy T _ hne hG).1 huv'
      obtain ⟨u', v', hu, hv, h⟩ := exists_hStep_induce_of_copy hU (hfr i) hG hψ
        ((hno (j₀ + i) (by omega) (by omega)).2 _ _ ψ hne hG hψ)
      rwa [Subtype.ext (hφ.injective hu), Subtype.ext (hφ.injective hv)] at h
  -- the `T[U]`-process is stable at a time `t ≤ M`
  have ht := hM ((FMS1.hProcess T G j₀).comap fun u : (U : Set W) => φ u)
    fun a b hab => hφ.inner a a.2 b b.2 hab
  have hst := Nat.sInf_mem (FMS1.runningTime_set_nonempty (T.induce (U : Set W))
    ((FMS1.hProcess T G j₀).comap fun u : (U : Set W) => φ u))
  change FMS1.hProcess _ _ (FMS1.runningTime _ _) =
    FMS1.hProcess _ _ (FMS1.runningTime _ _ + 1) at hst
  generalize FMS1.runningTime (T.induce (U : Set W))
    ((FMS1.hProcess T G j₀).comap fun u : (U : Set W) => φ u) = t at ht hst
  obtain ⟨hch, hcop⟩ := hno (j₀ + t) (by omega) (by omega)
  -- but round `j₀ + t` of the `T`-process adds a pair inside `φ(U)`
  refine hch (le_antisymm (hProcess_monotone T G (Nat.le_succ _)) fun x y hxy => ?_)
  by_contra hG
  rw [hProcess_succ] at hxy
  obtain ⟨ψ, hψ⟩ := (hStep_adj_iff_copy T _ hxy.ne hG).1 hxy
  obtain ⟨u, v, hu, hv, h⟩ := exists_hStep_induce_of_copy hU (hfr t) hG hψ
    (hcop _ _ ψ hxy.ne hG hψ)
  rw [← hproc t (by omega), ← hProcess_succ, ← hst, hproc t (by omega)] at h
  apply hG
  rw [← hu, ← hv]
  exact h

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Frame completion. Let `U` be a vertex cover of `T`, `φ` injective, and let `f` be injective on a set
`A ⊇ U` of vertices of `T` and reach all points of `φ(U)` except possibly `p`. Let `a₀b₀` be an edge of
`T` inside `A`. If `f` sends the other edges of `T` between `U` and `A` to edges of `G`, and `f c` is
adjacent to all unused outside vertices whenever `c ∈ U` has a neighbour outside `A`, then `f a₀` and
`f b₀` are adjacent after one round. -/
theorem hStep_adj_of_partial {T : SimpleGraph W} {U A : Finset W}
    (hU : T.IsVertexCover (U : Set W)) (hn : Fintype.card W < Fintype.card V) {φ : W → V}
    {G : SimpleGraph V} (hUA : U ⊆ A) (f : W → V) (hf : Set.InjOn f A) (p : V)
    (hp : ∀ u ∈ U, φ u ≠ p → ∃ a ∈ A, f a = φ u) {a₀ b₀ : W} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ A)
    (hab : T.Adj a₀ b₀)
    (h1 : ∀ c ∈ U, ∀ d ∈ A, T.Adj c d → ¬ (c = a₀ ∧ d = b₀) → ¬ (c = b₀ ∧ d = a₀) →
      G.Adj (f c) (f d))
    (h2 : ∀ c ∈ U, ∀ d, d ∉ A → T.Adj c d → ∀ w, w ∉ φ '' (U : Set W) → (∀ a ∈ A, f a ≠ w) →
      G.Adj (f c) w) : (FMS1.hStep T G).Adj (f a₀) (f b₀) := by
  classical
  have hsub : U.image φ ∪ A.image f ⊆ insert p (A.image f) := by
    intro w hw
    rcases Finset.mem_union.1 hw with h | h
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
      by_cases e : φ u = p
      · exact Finset.mem_insert.2 (Or.inl e)
      · obtain ⟨a, ha, e'⟩ := hp u hu e
        exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨a, ha, e'⟩)
    · exact Finset.mem_insert_of_mem h
  have hc1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hc2 : (A.image f).card ≤ A.card := Finset.card_image_le
  have hc3 := Finset.card_add_card_compl (U.image φ ∪ A.image f)
  obtain ⟨ψ, hinj, hA, hB⟩ := exists_extend A f (U.image φ ∪ A.image f)ᶜ hf
    (fun a ha h => Finset.mem_compl.1 h
      (Finset.mem_union_right _ (Finset.mem_image_of_mem f ha))) (by omega)
  have key : ∀ c ∈ U, ∀ d, T.Adj c d → ¬ (c = a₀ ∧ d = b₀) → ¬ (c = b₀ ∧ d = a₀) →
      G.Adj (ψ c) (ψ d) := by
    intro c hc d hcd e1 e2
    rw [hA c (hUA hc)]
    by_cases hd : d ∈ A
    · rw [hA d hd]
      exact h1 c hc d hd hcd e1 e2
    · have hw := Finset.mem_compl.1 (hB d hd)
      refine h2 c hc d hd hcd _ ?_ ?_
      · rintro ⟨u, hu, e⟩
        exact hw (Finset.mem_union_left _ (Finset.mem_image.2 ⟨u, hu, e⟩))
      · intro a ha e
        exact hw (Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, ha, e⟩))
  rw [← hA a₀ ha₀, ← hA b₀ hb₀]
  refine hStep_adj_of_edge hinj hab fun c d hcd e1 e2 => ?_
  rcases hU hcd with h | h
  · exact key c h d hcd e1 e2
  · exact (key d h c hcd.symm (fun e => e2 ⟨e.2, e.1⟩) fun e => e1 ⟨e.2, e.1⟩).symm

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- The first case of `lem_pair`: `a` has a leaf exit. -/
theorem pair_of_leafExit {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W) (U : Finset W)
    (hU : T.IsVertexCover (U : Set W)) (hn : Fintype.card W < Fintype.card V) (φ : W → V)
    (G : SimpleGraph V) (hφ : IsFrame T U φ G) (z : V) (hz : IsFullOutside U φ G z)
    (a b : W) (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) (h : HasLeafExit T U a) :
    (FMS1.hStep T G).Adj (φ a) (φ b) := by
  classical
  obtain ⟨q, hqU, haq, hq⟩ := h
  have hUz : ∀ c ∈ U, φ c ≠ z := fun c hc e => hz.1 ⟨c, hc, e⟩
  have hqb : q ≠ b := fun e => hqU (e ▸ hb)
  let f : W → V := fun w => if w = b then z else if w = q then φ b else φ w
  have fb : f b = z := by simp [f]
  have fq : f q = φ b := by simp [f, hqb]
  have fU : ∀ c ∈ U, c ≠ b → f c = φ c := fun c hc hcb => by
    have h1 : c ≠ q := fun e => hqU (e ▸ hc)
    simp [f, hcb, h1]
  have hA : ∀ d, d ∈ insert q U → d = b ∨ d = q ∨ (d ∈ U ∧ d ≠ b) := by
    intro d hd
    simp only [Finset.mem_insert] at hd
    tauto
  have hinj : Set.InjOn f (insert q U : Finset W) := by
    intro c hc d hd h
    rcases hA c hc with rfl | rfl | ⟨hc1, hcb⟩ <;> rcases hA d hd with rfl | rfl | ⟨hd1, hdb⟩
    · rfl
    · exact absurd (fq.symm.trans (h.symm.trans fb)) (hUz _ hb)
    · exact absurd ((fU d hd1 hdb).symm.trans (h.symm.trans fb)) (hUz d hd1)
    · exact absurd (fq.symm.trans (h.trans fb)) (hUz _ hb)
    · rfl
    · exact absurd (hφ.injective ((fU d hd1 hdb).symm.trans (h.symm.trans fq))) hdb
    · exact absurd ((fU c hc1 hcb).symm.trans (h.trans fb)) (hUz c hc1)
    · exact absurd (hφ.injective ((fU c hc1 hcb).symm.trans (h.trans fq))) hcb
    · exact hφ.injective ((fU c hc1 hcb).symm.trans (h.trans (fU d hd1 hdb)))
  have key := hStep_adj_of_partial (φ := φ) (G := G) (a₀ := a) (b₀ := q) hU hn
    (A := insert q U) (Finset.subset_insert q U) f hinj z
    (fun c hc _ => by
      by_cases hcb : c = b
      · exact ⟨q, by simp, by rw [fq, hcb]⟩
      · exact ⟨c, by simp [hc], fU c hc hcb⟩)
    (by simp [ha]) (by simp) haq ?_ ?_
  · rwa [fU a ha hab, fq] at key
  · intro c hc d hd hcd e1 _
    by_cases hcb : c = b
    · rw [hcb, fb]
      refine hz.2 _ fun e => hcd.ne (hcb.trans (hinj (by simp [hb]) hd (fb.trans e.symm)))
    · rw [fU c hc hcb]
      rcases hA d hd with rfl | rfl | ⟨hd1, hdb⟩
      · rw [fb]; exact hφ.outer c hc z hz.1
      · exact absurd ⟨hq c hcd.symm, rfl⟩ e1
      · rw [fU d hd1 hdb]; exact hφ.inner c hc d hd1 hcd
  · intro c hc d _ _ w hw hwA
    by_cases hcb : c = b
    · rw [hcb, fb]
      exact hz.2 w fun e => hwA b (by simp [hb]) (fb.trans e.symm)
    · rw [fU c hc hcb]; exact hφ.outer c hc w hw

/-- The second case of `lem_pair`: `a` and a third vertex `c` have no neighbour in `U`, and `c` has a
leaf exit. -/
theorem pair_of_lone {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W) (U : Finset W)
    (hU : T.IsVertexCover (U : Set W)) (hn : Fintype.card W < Fintype.card V) (φ : W → V)
    (G : SimpleGraph V) (hφ : IsFrame T U φ G) (z : V) (hz : IsFullOutside U φ G z)
    (a b c : W) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hla : IsLoneIn T U a) (h : HasLeafExit T U c) (hlc : IsLoneIn T U c) :
    (FMS1.hStep T G).Adj (φ a) (φ b) := by
  classical
  obtain ⟨q, hqU, hcq, hq⟩ := h
  have hUz : ∀ d ∈ U, φ d ≠ z := fun d hd e => hz.1 ⟨d, hd, e⟩
  have hqb : q ≠ b := fun e => hqU (e ▸ hb)
  -- first move `U ∪ {q}` inside itself, then send `b` to `z`
  let s : W → W := fun w => if w = q then b else if w = c then a else if w = a then c else w
  have sq : s q = b := by simp [s]
  have sc : s c = a := by simp [s, hcq.ne]
  have sa : s a = c := by
    have : a ≠ q := fun e => hqU (e ▸ ha)
    simp [s, this, hca.symm]
  have sU : ∀ d ∈ U, d ≠ c → d ≠ a → s d = d := fun d hd h1 h2 => by
    have : d ≠ q := fun e => hqU (e ▸ hd)
    simp [s, this, h1, h2]
  let f : W → V := fun w => if w = b then z else φ (s w)
  have fb : f b = z := by simp [f]
  have fs : ∀ d, d ≠ b → f d = φ (s d) := fun d hd => by simp [f, hd]
  have hA : ∀ d, d ∈ insert q U → d = q ∨ d = c ∨ d = a ∨ (d ∈ U ∧ d ≠ c ∧ d ≠ a) := by
    intro d hd
    simp only [Finset.mem_insert] at hd
    tauto
  have hsU : ∀ d ∈ insert q U, s d ∈ U := by
    intro d hd
    rcases hA d hd with e | e | e | ⟨h1, h2, h3⟩
    · rw [e, sq]; exact hb
    · rw [e, sc]; exact ha
    · rw [e, sa]; exact hc
    · rw [sU d h1 h2 h3]; exact h1
  have hsinj : ∀ d ∈ insert q U, ∀ e ∈ insert q U, d ≠ b → e ≠ b → s d = s e → d = e := by
    intro d hd e he hdb heb h
    rcases hA d hd with h1 | h1 | h1 | ⟨h1, h2, h3⟩ <;>
      rcases hA e he with k1 | k1 | k1 | ⟨k1, k2, k3⟩ <;>
      simp_all
  have hinj : Set.InjOn f (insert q U : Finset W) := by
    intro d hd e he h
    by_cases h1 : d = b <;> by_cases h2 : e = b
    · rw [h1, h2]
    · rw [h1, fb, fs e h2] at h
      exact absurd h.symm (hUz _ (hsU e he))
    · rw [h2, fb, fs d h1] at h
      exact absurd h (hUz _ (hsU d hd))
    · rw [fs d h1, fs e h2] at h
      exact hsinj d hd e he h1 h2 (hφ.injective h)
  have key := hStep_adj_of_partial (φ := φ) (G := G) (a₀ := c) (b₀ := q) hU hn
    (A := insert q U) (Finset.subset_insert q U) f hinj z
    (fun d hd _ => by
      by_cases h1 : d = b
      · exact ⟨q, by simp, by rw [fs q hqb, sq, h1]⟩
      by_cases h2 : d = a
      · exact ⟨c, by simp [hc], by rw [fs c hcb, sc, h2]⟩
      by_cases h3 : d = c
      · exact ⟨a, by simp [ha], by rw [fs a hab, sa, h3]⟩
      · exact ⟨d, by simp [hd], by rw [fs d h1, sU d hd h3 h2]⟩)
    (by simp [hc]) (by simp) hcq ?_ ?_
  · rwa [fs c hcb, sc, fs q hqb, sq] at key
  · intro d hd e he hde e1 _
    by_cases hdb : d = b
    · rw [hdb, fb]
      refine hz.2 _ fun h => hde.ne (hdb.trans (hinj (by simp [hb]) he (fb.trans h.symm)))
    by_cases heb : e = b
    · rw [heb, fb, fs d hdb]
      exact hφ.outer _ (hsU d (by simp [hd])) z hz.1
    have heq : e ≠ q := fun h => e1 ⟨hq d (h ▸ hde.symm), h⟩
    have heU : e ∈ U := (Finset.mem_insert.1 he).resolve_left heq
    have hdc : d ≠ c := fun h => hlc e heU (h ▸ hde)
    have hda : d ≠ a := fun h => hla e heU (h ▸ hde)
    have hec : e ≠ c := fun h => hlc d hd (h ▸ hde.symm)
    have hea : e ≠ a := fun h => hla d hd (h ▸ hde.symm)
    rw [fs d hdb, fs e heb, sU d hd hdc hda, sU e heU hec hea]
    exact hφ.inner d hd e heU hde
  · intro d hd e _ _ w hw hwA
    by_cases hdb : d = b
    · rw [hdb, fb]
      exact hz.2 w fun h => hwA b (by simp [hb]) (fb.trans h.symm)
    · rw [fs d hdb]; exact hφ.outer _ (hsU d (by simp [hd])) w hw

/-- A pair inside the cover, once an outside vertex has full degree. Let `U` be a vertex cover of `T`,
framed by `φ` in `G`, on a host with more vertices than `T`, and let `z` be an outside vertex adjacent
to all other vertices. Let `a ≠ b` be in `U`, and suppose

* `a` has a leaf exit, or
* `a` has no neighbour in `U`, and some `c` in `U` has a leaf exit and no neighbour in `U`.

Then `φ a` and `φ b` are adjacent after one round. -/
theorem lem_pair {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W) (U : Finset W)
    (hU : T.IsVertexCover (U : Set W)) (hn : Fintype.card W < Fintype.card V) (φ : W → V)
    (G : SimpleGraph V) (hφ : IsFrame T U φ G) (z : V) (hz : IsFullOutside U φ G z)
    (a b : W) (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b)
    (h : HasLeafExit T U a ∨
      (IsLoneIn T U a ∧ ∃ c ∈ U, HasLeafExit T U c ∧ IsLoneIn T U c)) :
    (FMS1.hStep T G).Adj (φ a) (φ b) := by
  rcases h with h | ⟨hla, c, hc, h, hlc⟩
  · exact pair_of_leafExit T U hU hn φ G hφ z hz a b ha hb hab h
  · by_cases hca : c = a
    · exact pair_of_leafExit T U hU hn φ G hφ z hz a b ha hb hab (hca ▸ h)
    by_cases hcb : c = b
    · exact (pair_of_leafExit T U hU hn φ G hφ z hz b a hb ha hab.symm (hcb ▸ h)).symm
    · exact pair_of_lone T U hU hn φ G hφ z hz a b c ha hb hc hab hca hcb hla h hlc

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- Enough outside neighbours give full degree. Let `U` be a vertex cover of `T`, framed by `φ` in `G`, on
a host with more vertices than `T`. Let `u ∈ U` have a leaf exit and at least two exits. If a vertex `v`
outside `φ(U)` has at least `|ex(u)| - 2` neighbours outside `φ(U)`, then after one round `v` is
adjacent to all other vertices. -/
theorem lem_threshold {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W) (U : Finset W)
    (hU : T.IsVertexCover (U : Set W)) (hn : Fintype.card W < Fintype.card V) (φ : W → V)
    (G : SimpleGraph V) (hφ : IsFrame T U φ G) (u : W) (hu : u ∈ U) (hleaf : HasLeafExit T U u)
    (h2 : 2 ≤ (exits T U u).card) (v : V) (hv : v ∉ φ '' (U : Set W))
    (hdeg : (exits T U u).card ≤ (outsideNbrs U φ G v).card + 2) :
    IsFullOutside U φ (FMS1.hStep T G) v := by
  classical
  refine ⟨hv, fun y hyv => ?_⟩
  by_cases hvy : G.Adj v y
  · exact le_hStep T G hvy
  have hy : y ∉ φ '' (U : Set W) := by
    rintro ⟨c, hc, rfl⟩
    exact hvy (hφ.outer c hc v hv).symm
  obtain ⟨q, hqU, huq, hq⟩ := hleaf
  have hmem : ∀ d, d ∈ exits T U u ↔ T.Adj u d ∧ d ∉ U := fun d => by simp [exits]
  have hqE : q ∈ exits T U u := (hmem q).2 ⟨huq, hqU⟩
  obtain ⟨p, hpE, hpq⟩ := Finset.exists_mem_ne (by omega : 1 < (exits T U u).card) q
  have hp := (hmem p).1 hpE
  -- the exits other than `q` and `p` go to outside neighbours of `v`
  have hcard : (((exits T U u).erase q).erase p).card ≤ (outsideNbrs U φ G v).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpq, hpE⟩), Finset.card_erase_of_mem hqE]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (α := (((exits T U u).erase q).erase p)) (β := outsideNbrs U φ G v) (by rw [Fintype.card_coe, Fintype.card_coe]; exact hcard)
  have hUout : ∀ c ∈ U, ∀ w, w ∉ φ '' (U : Set W) → φ c ≠ w := fun c hc w hw e => hw ⟨c, hc, e⟩
  have hqu : q ≠ u := huq.ne'
  have hpu : p ≠ u := hp.1.ne'
  let f : W → V := fun w => if w = u then v else if w = q then φ u else if w = p then y else
    if h : w ∈ ((exits T U u).erase q).erase p then (g ⟨w, h⟩).1 else φ w
  have fu : f u = v := by simp [f]
  have fq : f q = φ u := by simp [f, hqu]
  have fp : f p = y := by simp [f, hpu, hpq]
  have fU : ∀ c ∈ U, c ≠ u → f c = φ c := fun c hc hcu => by
    have h1 : c ≠ q := fun e => hqU (e ▸ hc)
    have h2 : c ≠ p := fun e => hp.2 (e ▸ hc)
    have h3 : c ∉ exits T U u := fun e => ((hmem c).1 e).2 hc
    simp [f, hcu, h1, h2, h3]
  have fR : ∀ d (h : d ∈ ((exits T U u).erase q).erase p), f d = (g ⟨d, h⟩).1 := fun d h => by
    have h' := h
    simp only [Finset.mem_erase] at h'
    have h1 : d ≠ u := ((hmem d).1 h'.2.2).1.ne'
    simp only [f, if_neg h1, if_neg h'.2.1, if_neg h'.1, dif_pos h]
  have fR' : ∀ d ∈ ((exits T U u).erase q).erase p,
      f d ∉ φ '' (U : Set W) ∧ G.Adj v (f d) := fun d h => by
    have := (g ⟨d, h⟩).2
    rw [fR d h]
    simpa only [outsideNbrs, Finset.mem_filter, Finset.mem_univ, true_and] using this
  have hA : ∀ d, d ∈ U ∪ exits T U u →
      d = u ∨ d = q ∨ d = p ∨ d ∈ ((exits T U u).erase q).erase p ∨ (d ∈ U ∧ d ≠ u) := by
    intro d hd
    simp only [Finset.mem_union, Finset.mem_erase] at hd ⊢
    tauto
  have hinj : Set.InjOn f (U ∪ exits T U u : Finset W) := by
    -- the ten pairs of different kinds; the rest by symmetry
    have n1 : f u ≠ f q := by rw [fu, fq]; exact (hUout u hu v hv).symm
    have n2 : f u ≠ f p := by rw [fu, fp]; exact hyv.symm
    have n3 : ∀ d ∈ ((exits T U u).erase q).erase p, f u ≠ f d := fun d h => by
      rw [fu]; exact (fR' d h).2.ne
    have n4 : ∀ d, d ∈ U ∧ d ≠ u → f u ≠ f d := fun d h => by
      rw [fu, fU d h.1 h.2]; exact (hUout d h.1 v hv).symm
    have n5 : f q ≠ f p := by rw [fq, fp]; exact hUout u hu y hy
    have n6 : ∀ d ∈ ((exits T U u).erase q).erase p, f q ≠ f d := fun d h => by
      rw [fq]; exact hUout u hu _ (fR' d h).1
    have n7 : ∀ d, d ∈ U ∧ d ≠ u → f q ≠ f d := fun d h => by
      rw [fq, fU d h.1 h.2]; exact fun e => h.2 (hφ.injective e).symm
    have n8 : ∀ d ∈ ((exits T U u).erase q).erase p, f p ≠ f d := fun d h => by
      rw [fp]; exact fun e => hvy (e ▸ (fR' d h).2)
    have n9 : ∀ d, d ∈ U ∧ d ≠ u → f p ≠ f d := fun d h => by
      rw [fp, fU d h.1 h.2]; exact (hUout d h.1 y hy).symm
    have n10 : ∀ c ∈ ((exits T U u).erase q).erase p, ∀ d, d ∈ U ∧ d ≠ u → f c ≠ f d :=
      fun c hc d h => by
        rw [fU d h.1 h.2]; exact (hUout d h.1 _ (fR' c hc).1).symm
    intro c hc d hd h
    rcases hA c hc with hc | hc | hc | hc | hc <;> rcases hA d hd with hd | hd | hd | hd | hd
    · rw [hc, hd]
    · rw [hc, hd] at h; exact absurd h n1
    · rw [hc, hd] at h; exact absurd h n2
    · rw [hc] at h; exact absurd h (n3 d hd)
    · rw [hc] at h; exact absurd h (n4 d hd)
    · rw [hc, hd] at h; exact absurd h.symm n1
    · rw [hc, hd]
    · rw [hc, hd] at h; exact absurd h n5
    · rw [hc] at h; exact absurd h (n6 d hd)
    · rw [hc] at h; exact absurd h (n7 d hd)
    · rw [hc, hd] at h; exact absurd h.symm n2
    · rw [hc, hd] at h; exact absurd h.symm n5
    · rw [hc, hd]
    · rw [hc] at h; exact absurd h (n8 d hd)
    · rw [hc] at h; exact absurd h (n9 d hd)
    · rw [hd] at h; exact absurd h.symm (n3 c hc)
    · rw [hd] at h; exact absurd h.symm (n6 c hc)
    · rw [hd] at h; exact absurd h.symm (n8 c hc)
    · rw [fR c hc, fR d hd] at h
      exact congrArg Subtype.val (g.injective (Subtype.ext h))
    · exact absurd h (n10 c hc d hd)
    · rw [hd] at h; exact absurd h.symm (n4 c hc)
    · rw [hd] at h; exact absurd h.symm (n7 c hc)
    · rw [hd] at h; exact absurd h.symm (n9 c hc)
    · exact absurd h.symm (n10 d hd c hc)
    · rw [fU c hc.1 hc.2, fU d hd.1 hd.2] at h
      exact hφ.injective h
  have key := hStep_adj_of_partial (φ := φ) (G := G) (a₀ := u) (b₀ := p) hU hn
    (A := U ∪ exits T U u) Finset.subset_union_left f hinj v
    (fun c hc _ => by
      by_cases hcu : c = u
      · exact ⟨q, Finset.mem_union_right _ hqE, by rw [fq, hcu]⟩
      · exact ⟨c, Finset.mem_union_left _ hc, fU c hc hcu⟩)
    (Finset.mem_union_left _ hu) (Finset.mem_union_right _ hpE) hp.1 ?_ ?_
  · rwa [fu, fp] at key
  · intro c hc d hd hcd e1 _
    by_cases hcu : c = u
    · rw [hcu] at hcd e1 ⊢
      rw [fu]
      rcases hA d hd with h | h | h | h | h
      · exact absurd h hcd.ne'
      · rw [h, fq]; exact (hφ.outer u hu v hv).symm
      · exact absurd ⟨rfl, h⟩ e1
      · exact (fR' d h).2
      · rw [fU d h.1 h.2]; exact (hφ.outer d h.1 v hv).symm
    · rw [fU c hc hcu]
      rcases hA d hd with h | h | h | h | h
      · rw [h, fu]; exact hφ.outer c hc v hv
      · exact absurd (hq c (h ▸ hcd.symm)) hcu
      · rw [h, fp]; exact hφ.outer c hc y hy
      · exact hφ.outer c hc _ (fR' d h).1
      · rw [fU d h.1 h.2]; exact hφ.inner c hc d h.1 hcd
  · intro c hc d hd hcd w hw _
    by_cases hcu : c = u
    · rw [hcu] at hcd
      by_cases hdU : d ∈ U
      · exact absurd (Finset.mem_union_left _ hdU) hd
      · exact absurd (Finset.mem_union_right _ ((hmem d).2 ⟨hcd, hdU⟩)) hd
    · rw [fU c hc hcu]; exact hφ.outer c hc w hw

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- A set `E` of edges of a graph without cycles, all with both ends in the non-empty vertex set `X`, has
at most `|X| - 1` members. -/
theorem forest_card_edges_lt {W : Type*} (T : SimpleGraph W) (hT : T.IsAcyclic) (X : Finset W)
    (hX : X.Nonempty) (E : Finset (Sym2 W)) (hE : ∀ e ∈ E, e ∈ T.edgeSet)
    (hEX : ∀ e ∈ E, ∀ v ∈ e, v ∈ X) : E.card + 1 ≤ X.card := by
  classical
  haveI : Nonempty X := hX.to_subtype
  obtain ⟨F, hHF, -, hF⟩ := (connected_top (V := X)).exists_isTree_le_of_le_of_isAcyclic
    le_top (hT.induce (X : Set W))
  have h1 := hF.card_edgeFinset
  rw [Fintype.card_coe] at h1
  rw [← h1]
  refine Nat.succ_le_succ (le_trans (Finset.card_le_card ?_)
    (Finset.card_image_le (s := F.edgeFinset) (f := Sym2.map Subtype.val)))
  intro e he
  have h2 := hE e he
  have h3 := hEX e he
  induction e using Sym2.ind with
  | _ a b =>
    refine Finset.mem_image.2 ⟨s(⟨a, h3 a (by simp)⟩, ⟨b, h3 b (by simp)⟩), ?_, by simp⟩
    rw [mem_edgeFinset, mem_edgeSet]
    exact hHF h2

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- Counting edges between two vertex sets of a forest. Let `A` and `B` be disjoint vertex sets of a graph
`T` without cycles, `A` non-empty, such that every vertex of `A` has at least `m` neighbours in `B`.
Then `m |A| + 1 ≤ |A| + |B|`. -/
theorem lem_tree_degree {W : Type*} [Fintype W] (T : SimpleGraph W) (hT : T.IsAcyclic)
    (A B : Finset W) (hA : A.Nonempty) (hAB : Disjoint A B) (m : ℕ)
    (hm : ∀ a ∈ A, ∃ N ⊆ B, m ≤ N.card ∧ ∀ b ∈ N, T.Adj a b) :
    m * A.card + 1 ≤ A.card + B.card := by
  classical
  choose! N hNB hNm hNT using hm
  have h1 : m * A.card ≤ (A.sigma N).card := by
    rw [Finset.card_sigma, mul_comm, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ hNm
  have h2 : ((A.sigma N).image fun p => s(p.1, p.2)).card = (A.sigma N).card := by
    refine Finset.card_image_of_injOn ?_
    rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
    obtain ⟨ha, hb⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp)
    obtain ⟨hc, hd⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hq)
    rcases Sym2.eq_iff.1 h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · obtain rfl : a = c := h3
      obtain rfl : b = d := h4
      rfl
    · have h5 : a = d := h3
      exact absurd (h5 ▸ hNB c hc hd) (Finset.disjoint_left.1 hAB ha)
  have h3 := forest_card_edges_lt T hT (A ∪ B) (hA.mono Finset.subset_union_left)
    ((A.sigma N).image fun p => s(p.1, p.2))
    (by
      intro e he
      obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨ha, hb⟩ := Finset.mem_sigma.1 hp
      exact hNT a ha b hb)
    (by
      intro e he v hv
      obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨ha, hb⟩ := Finset.mem_sigma.1 hp
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact Finset.mem_union_left _ ha
      · exact Finset.mem_union_right _ (hNB a ha hb))
  rw [Finset.card_union_of_disjoint hAB] at h3
  omega

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- Where a copy can place the cover. Let `T` be a tree with a vertex cover `U`, framed by `φ` in `G`, in
which every vertex has at least `δ` exits. Suppose every vertex outside `φ(U)` that is not adjacent to
all others has at most `δ - 3` neighbours outside `φ(U)`. Let `ψ` be a copy of `T` through a pair `xy`
that is no edge of `G`. Then `ψ` sends every vertex of `U` into `φ(U)` or to an outside vertex of full
degree, and both `x` and `y` lie in `φ(U)`. -/
theorem lem_count {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W) (hT : T.IsTree)
    (U : Finset W) (hU : T.IsVertexCover (U : Set W)) (φ : W → V) (G : SimpleGraph V)
    (hφ : IsFrame T U φ G) (δ : ℕ) (hδ : ∀ u ∈ U, δ ≤ (exits T U u).card)
    (hfew : ∀ v, v ∉ φ '' (U : Set W) → ¬ IsFullOutside U φ G v →
      (outsideNbrs U φ G v).card + 3 ≤ δ)
    (x y : V) (hxy : ¬ G.Adj x y) (ψ : W → V) (hψ : IsCopyThrough T G x y ψ) :
    (∀ u ∈ U, ψ u ∈ φ '' (U : Set W) ∨ IsFullOutside U φ G (ψ u)) ∧
      x ∈ φ '' (U : Set W) ∧ y ∈ φ '' (U : Set W) := by
  classical
  obtain ⟨hinj, hadj, a₀, b₀, hab₀, hx, hy⟩ := hψ
  -- `P` is the image of the cover, `D` the outside vertices of full degree
  obtain ⟨P, hP⟩ : ∃ P : Finset V, ∀ v, v ∈ P ↔ v ∈ φ '' (U : Set W) :=
    ⟨U.image φ, fun v => by rw [← Finset.mem_coe, Finset.coe_image]⟩
  have hPcard : P.card ≤ U.card := by
    refine le_trans (Finset.card_le_card (t := U.image φ) fun v hv => ?_) Finset.card_image_le
    rw [← Finset.mem_coe, Finset.coe_image]
    exact (hP v).1 hv
  obtain ⟨D, hD⟩ : ∃ D : Finset V, ∀ v, v ∈ D ↔ IsFullOutside U φ G v :=
    ⟨Finset.univ.filter fun v => IsFullOutside U φ G v, fun v => by simp⟩
  have hAempty : ∀ u ∈ U, ψ u ∈ P ∪ D := by
    by_contra hn
    push Not at hn
    obtain ⟨u₀, hu₀, hu₀'⟩ := hn
    have hA : (U.filter fun u => ψ u ∉ P ∪ D).Nonempty := ⟨u₀, Finset.mem_filter.2 ⟨hu₀, hu₀'⟩⟩
    -- the count of the images
    have hB : (U.filter fun u => ψ u ∈ P ∪ D).card +
        (Finset.univ.filter fun w => w ∉ U ∧ ψ w ∈ P ∪ D).card ≤ P.card + D.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun w h h' =>
        (Finset.mem_filter.1 h').2.1 (Finset.mem_filter.1 h).1),
        ← Finset.card_image_of_injective _ hinj]
      refine le_trans (Finset.card_le_card fun v hv => ?_) (Finset.card_union_le P D)
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
      rcases Finset.mem_union.1 hw with h | h
      · exact (Finset.mem_filter.1 h).2
      · exact (Finset.mem_filter.1 h).2.2
    have hsplit := Finset.card_filter_add_card_filter_not (s := U) (fun u => ψ u ∈ P ∪ D)
    have hdeg := lem_tree_degree T hT.isAcyclic (U.filter fun u => ψ u ∉ P ∪ D)
      (Finset.univ.filter fun w => w ∉ U ∧ ψ w ∈ P ∪ D) hA
      (Finset.disjoint_left.2 fun w h h' =>
        (Finset.mem_filter.1 h').2.1 (Finset.mem_filter.1 h).1) (D.card + 2) (fun u hu => by
        obtain ⟨huU, huA⟩ := Finset.mem_filter.1 hu
        have huP : ψ u ∉ P := fun h => huA (Finset.mem_union_left _ h)
        have huD : ψ u ∉ D := fun h => huA (Finset.mem_union_right _ h)
        have hf := hfew (ψ u) (fun h => huP ((hP _).2 h)) (fun h => huD ((hD _).2 h))
        have hDsub : D ⊆ outsideNbrs U φ G (ψ u) := fun z hz =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, ((hD z).1 hz).1,
            (((hD z).1 hz).2 _ (fun h => huD (by rw [h]; exact hz))).symm⟩
        have hO := Finset.card_sdiff_add_card_eq_card hDsub
        refine ⟨(exits T U u).filter fun w => ψ w ∈ P ∪ D, fun b hb => ?_, ?_, fun b hb => ?_⟩
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hb
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h1).2.2, h2⟩
        · have hsp := Finset.card_filter_add_card_filter_not (s := exits T U u)
            (fun w => ψ w ∈ P ∪ D)
          have hrest : ((exits T U u).filter fun w => ψ w ∉ P ∪ D).card ≤
              (outsideNbrs U φ G (ψ u) \ D).card + 1 := by
            rw [← Finset.card_image_of_injective _ hinj]
            refine le_trans (Finset.card_le_card
              (t := insert (if ψ u = x then y else x) (outsideNbrs U φ G (ψ u) \ D))
              fun v hv => ?_) (Finset.card_insert_le _ _)
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
            obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
            have h3 := (Finset.mem_filter.1 h1).2.1
            rcases hadj u w h3 with h | ⟨h4, h5⟩ | ⟨h4, h5⟩
            · refine Finset.mem_insert_of_mem (Finset.mem_sdiff.2
                ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h' => ?_, h⟩, fun h' => ?_⟩)
              · exact h2 (Finset.mem_union_left _ ((hP _).2 h'))
              · exact h2 (Finset.mem_union_right _ h')
            · rw [if_pos h4, h5]
              exact Finset.mem_insert_self _ _
            · have h6 : ψ u ≠ x := fun h => h3.ne (hinj (h.trans h5.symm))
              rw [if_neg h6, h5]
              exact Finset.mem_insert_self _ _
          have h9 := hδ u huU
          omega
        · exact (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).2.1)
    have hApos := hA.card_pos
    have hmul : D.card ≤ D.card * (U.filter fun u => ψ u ∉ P ∪ D).card :=
      Nat.le_mul_of_pos_right _ hApos
    rw [add_mul] at hdeg
    omega
  have h1 : ∀ u ∈ U, ψ u ∈ φ '' (U : Set W) ∨ IsFullOutside U φ G (ψ u) := fun u hu =>
    (Finset.mem_union.1 (hAempty u hu)).imp (hP _).1 (hD _).1
  -- an end of the new pair that is the image of a cover vertex puts both ends into the frame
  have key : ∀ a b, a ∈ U → T.Adj a b → ¬ G.Adj (ψ a) (ψ b) →
      ψ a ∈ φ '' (U : Set W) ∧ ψ b ∈ φ '' (U : Set W) := by
    intro a b ha hab hn
    have h2 : ψ a ∈ φ '' (U : Set W) :=
      (h1 a ha).resolve_right fun h => hn (h.2 _ (hinj.ne hab.ne'))
    refine ⟨h2, ?_⟩
    by_contra h3
    obtain ⟨u, hu, he⟩ := h2
    exact hn (he ▸ hφ.outer u (Finset.mem_coe.1 hu) _ h3)
  refine ⟨h1, ?_⟩
  subst hx hy
  rcases hU hab₀ with h | h
  · exact key a₀ b₀ (Finset.mem_coe.1 h) hab₀ hxy
  · exact (key b₀ a₀ (Finset.mem_coe.1 h) hab₀.symm fun h' => hxy h'.symm).symm

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- The number of rounds when every cover vertex has a leaf exit. Let `T` be a tree with a vertex cover `U`
in which every vertex has a leaf exit and at least `δ ≥ 3` exits, and some vertex has exactly `δ`.
Suppose the process of the induced graph `T[U]`, on its own vertex set and from any start graph that
contains `T[U]`, stops within `M` rounds. Then the `T`-process on any host with more vertices than `T`
stops within `3 + M + δ` rounds. -/
theorem lem_leafy_rounds {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W) (hT : T.IsTree)
    (U : Finset W) (hU : T.IsVertexCover (U : Set W)) (hleaf : ∀ u ∈ U, HasLeafExit T U u)
    (δ : ℕ) (h3 : 3 ≤ δ) (hδ : ∀ u ∈ U, δ ≤ (exits T U u).card)
    (hmin : ∃ u ∈ U, (exits T U u).card = δ) (M : ℕ)
    (hM : ∀ H : SimpleGraph (U : Set W), T.induce (U : Set W) ≤ H →
      FMS1.runningTime (T.induce (U : Set W)) H ≤ M)
    (hn : Fintype.card W < Fintype.card V) (G : SimpleGraph V) :
    FMS1.runningTime T G ≤ 3 + M + δ := by
  classical
  rcases Nat.eq_zero_or_pos (FMS1.runningTime T G) with h0 | h0
  · omega
  obtain ⟨φ, hinj, hφ⟩ := exists_copy_of_pos h0
  have hcov : IsRankedCover T U fun _ => 1 := by
    refine ⟨hU, fun _ _ => le_rfl, fun u hu => ?_⟩
    obtain ⟨q, hq, huq, h⟩ := hleaf u hu
    exact ⟨q, hq, huq, fun c hc hne => absurd (h c hc) hne⟩
  have hF3 : IsFrame T U φ (FMS1.hProcess T G 3) :=
    (lem_spread T U _ hcov 1 (fun _ _ => le_rfl) G 1 φ hinj hφ).2 hn
  have hF : ∀ j, 3 ≤ j → IsFrame T U φ (FMS1.hProcess T G j) := fun j hj =>
    hF3.mono (hProcess_monotone T G hj)
  obtain ⟨u₀, hu₀, hu₀δ⟩ := hmin
  -- outside vertices with many outside neighbours become full
  have hthr : ∀ j, 3 ≤ j → ∀ v, v ∉ φ '' (U : Set W) →
      δ ≤ (outsideNbrs U φ (FMS1.hProcess T G j) v).card + 2 →
      IsFullOutside U φ (FMS1.hProcess T G (j + 1)) v := by
    intro j hj v hv h
    rw [hProcess_succ]
    exact lem_threshold T U hU hn φ _ (hF j hj) u₀ hu₀ (hleaf u₀ hu₀) (by omega) v hv (by omega)
  refine runningTime_le_of_forall_ne fun hne => ?_
  -- phase 1: a full vertex at time `4 + M`
  have hP1 : ∃ z, IsFullOutside U φ (FMS1.hProcess T G (4 + M)) z := by
    obtain ⟨j, hj1, hj2, hj | ⟨x, y, ψ, hxy, hnadj, hψ, himg⟩⟩ :=
      lem_cover_rounds T U hU hn.le φ G 3 hF3 M hM
    · exact absurd hj (hne j (by omega))
    by_contra hno
    push Not at hno
    have hno' : ∀ z, ¬ IsFullOutside U φ (FMS1.hProcess T G (j + 1)) z := fun z hz =>
      hno z (hz.mono (hProcess_monotone T G (by omega)))
    have hc := (lem_count T hT U hU φ _ (hF j hj1) δ hδ (fun v hv _ => by
      by_contra h
      exact hno' v (hthr j hj1 v hv (by omega))) x y hnadj ψ hψ).1
    apply himg
    have hsub : U.image ψ ⊆ U.image φ := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
      rcases hc u hu with ⟨a, ha, e⟩ | h
      · exact Finset.mem_image.2 ⟨a, ha, e⟩
      · exact absurd (h.mono (hProcess_monotone T G (Nat.le_succ j))) (hno' _)
    have := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hψ.1])
    rw [← Finset.coe_image, ← Finset.coe_image, this]
  obtain ⟨z, hz⟩ := hP1
  -- phase 2: `φ(U)` is a clique from time `5 + M` on
  have hcl : ∀ j, 5 + M ≤ j → ∀ a ∈ U, ∀ b ∈ U, a ≠ b →
      (FMS1.hProcess T G j).Adj (φ a) (φ b) := by
    intro j hj a ha b hb hab
    apply hProcess_monotone T G (show 4 + M + 1 ≤ j by omega)
    rw [hProcess_succ]
    exact lem_pair T U hU hn φ _ (hF _ (by omega)) z hz a b ha hb hab (Or.inl (hleaf a ha))
  -- phase 3: the number of full vertices grows
  let D : ℕ → Finset V := fun j =>
    Finset.univ.filter fun v => IsFullOutside U φ (FMS1.hProcess T G j) v
  have hD : ∀ j v, v ∈ D j ↔ IsFullOutside U φ (FMS1.hProcess T G j) v := fun j v => by simp [D]
  have hDsub : ∀ j, D j ⊆ D (j + 1) := fun j v hv =>
    (hD _ _).2 (((hD _ _).1 hv).mono (hProcess_monotone T G (Nat.le_succ j)))
  have hgrow : ∀ i, i ≤ δ - 3 → i + 1 ≤ (D (5 + M + i)).card := by
    intro i
    induction i with
    | zero =>
      intro _
      exact Finset.card_pos.2 ⟨z, (hD _ _).2 (hz.mono (hProcess_monotone T G (by omega)))⟩
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have hlt : (D (5 + M + i)).card < (D (5 + M + i + 1)).card := by
        refine Finset.card_lt_card (lt_of_le_of_ne (hDsub _) fun heq => ?_)
        have hns := hne (5 + M + i) (by omega)
        obtain ⟨x, y, hxy, hn'⟩ : ∃ x y, (FMS1.hProcess T G (5 + M + i + 1)).Adj x y ∧
            ¬ (FMS1.hProcess T G (5 + M + i)).Adj x y := by
          by_contra hno
          push Not at hno
          exact hns (le_antisymm (hProcess_monotone T G (Nat.le_succ _)) fun x y h => hno x y h)
        have hs := hxy
        rw [hProcess_succ] at hs
        obtain ⟨ψ, hψ⟩ := (hStep_adj_iff_copy T _ hxy.ne hn').1 hs
        obtain ⟨-, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩ := lem_count T hT U hU φ _ (hF _ (by omega)) δ hδ
          (fun v hv hnf => by
            by_contra h
            exact hnf ((hD _ _).1 (heq ▸ (hD _ _).2 (hthr _ (by omega) v hv (by omega)))))
          x y hn' ψ hψ
        exact hn' (hcl _ (by omega) a ha b hb fun e => hxy.ne (by rw [e]))
      have e : 5 + M + (i + 1) = 5 + M + i + 1 := by omega
      rw [e]
      omega
  have hlast := hgrow (δ - 3) le_rfl
  have e : 3 + M + δ = 5 + M + (δ - 3) + 1 := by omega
  rw [e]
  refine (hF _ (by omega)).eq_top (hcl _ (by omega)) fun v w hv hw hvw => ?_
  by_cases hfull : IsFullOutside U φ (FMS1.hProcess T G (5 + M + (δ - 3))) v
  · exact (hfull.mono (hProcess_monotone T G (Nat.le_succ _))).2 w hvw.symm
  · refine (hthr _ (by omega) v hv ?_).2 w hvw.symm
    have hsub : D (5 + M + (δ - 3)) ⊆ outsideNbrs U φ (FMS1.hProcess T G (5 + M + (δ - 3))) v := by
      intro d hd
      have hd' := (hD _ _).1 hd
      have hdv : v ≠ d := fun e => hfull (e ▸ hd')
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hd'.1, (hd'.2 v hdv).symm⟩
    have := Finset.card_le_card hsub
    omega

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- The bound when no two consecutive spine vertices are leafless. Let the first and the last of the
`k ≥ 2` spine vertices of the caterpillar `Cat k l` on `t` vertices have a leaf, not in case H, and let
the distance back to the last hairy spine vertex be at most 1 everywhere. Then its process on any graph
with `n ≥ 2t` vertices has running time at most `t - 1`. (That `Cat k l` is a tree is true for all
these `k`, `l`; it is a hypothesis here because it comes for free from the abstract caterpillar.) -/
theorem lem_cat_f2 (k : ℕ) (l : ℕ → ℕ) (hk : 2 ≤ k) (h0 : 1 ≤ l 0) (h1 : 1 ≤ l (k - 1))
    (hT : (Cat k l).IsTree) (hH : ¬ CaseH k l) (hgap : ∀ i < k, gap l i ≤ 1)
    (n : ℕ) (hn : 2 * Fintype.card (CatVert k l) ≤ n) (G : SimpleGraph (Fin n)) :
    FMS1.runningTime (Cat k l) G + 1 ≤ Fintype.card (CatVert k l) := by
  classical
  have hcov := (lem_cat_cover k l hk h0 h1).1.cover
  have hhairy : ∀ u ∈ catCover k l, ∃ i : Fin k, u = .inl i ∧ 1 ≤ l i := by
    intro u hu
    obtain ⟨i, rfl, he⟩ := exists_of_mem_catCover hu
    have := hgap i i.isLt
    exact ⟨i, rfl, (hairy_or_two_le h0 he).resolve_right (by omega)⟩
  have hmem : ∀ i : Fin k, 1 ≤ l i → (Sum.inl i : CatVert k l) ∈ catCover k l := by
    intro i hi
    rw [inl_mem_catCover, gap_of_hairy hi]
    exact Even.zero
  have ha := hmem ⟨0, by omega⟩ h0
  have hb := hmem ⟨k - 1, by omega⟩ h1
  have hs : 2 ≤ (catCover k l).card := by
    refine Finset.one_lt_card.2 ⟨_, ha, _, hb, fun h => ?_⟩
    have := congrArg Fin.val (Sum.inl.inj h)
    simp only at this
    omega
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (catCover k l)
    (fun u => (exits (Cat k l) (catCover k l) u).card) ⟨_, ha⟩
  have h3 : 3 ≤ (exits (Cat k l) (catCover k l) m).card := by
    obtain ⟨i, rfl, hi⟩ := hhairy m hm
    exact three_le_exits hH i hi
  obtain ⟨P, hP⟩ := lem_cat_blocks k l
  have hc : Fintype.card (catCover k l : Set (CatVert k l)) = (catCover k l).card := by simp
  have hround := lem_leafy_rounds (Cat k l) hT (catCover k l) hcov
    (fun u hu => by
      obtain ⟨i, rfl, hi⟩ := hhairy u hu
      exact cat_hasLeafExit i hi)
    _ h3 hmin ⟨m, hm, rfl⟩
    (((Cat k l).induce (catCover k l : Set (CatVert k l))).edgeSet.ncard +
      3 * (catCover k l).card - 6)
    (fun H hle => by
      have := (lem_forest_rounds _ P hP H hle).1 (by omega)
      omega)
    (by
      have : 0 < Fintype.card (CatVert k l) := Fintype.card_pos_iff.2 ⟨.inl ⟨0, by omega⟩⟩
      rw [Fintype.card_fin]
      omega) G
  have hcount := lem_edge_count (Cat k l) hT (catCover k l) hcov
  have hsum := Finset.card_nsmul_le_sum (catCover k l)
    (fun u => (exits (Cat k l) (catCover k l) u).card) _ hmin
  rw [smul_eq_mul] at hsum
  obtain ⟨s, hs'⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h3
  have hmul : (catCover k l).card * (exits (Cat k l) (catCover k l) m).card =
      s * d + 3 * s + 2 * d + 6 := by
    rw [hs', hd]
    ring
  have := Nat.zero_le (s * d)
  generalize s * d = p at *
  omega

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- One outside neighbour is enough. Let `U` be a vertex cover of `T`, framed by `φ` in `G`, on a host with
more vertices than `T`, and let some `u ∈ U` have exactly two exits and no neighbour in `U`. If `v`,
`x`, `y` are different vertices outside `φ(U)` and `v` is adjacent to `x`, then `v` is adjacent to `y`
after one round. -/
theorem lem_outside_spread {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W)
    (U : Finset W) (hU : T.IsVertexCover (U : Set W)) (hn : Fintype.card W < Fintype.card V)
    (φ : W → V) (G : SimpleGraph V) (hφ : IsFrame T U φ G) (u : W) (hu : u ∈ U)
    (h2 : (exits T U u).card = 2) (hlone : IsLoneIn T U u) (v x y : V)
    (hv : v ∉ φ '' (U : Set W)) (hx : x ∉ φ '' (U : Set W)) (hy : y ∉ φ '' (U : Set W))
    (hvy : v ≠ y) (hxy : x ≠ y) (hvx : G.Adj v x) : (FMS1.hStep T G).Adj v y := by
  classical
  obtain ⟨p, q, hpq, hex⟩ := Finset.card_eq_two.1 h2
  have hmem : ∀ d, d ∈ exits T U u ↔ T.Adj u d ∧ d ∉ U := fun d => by simp [exits]
  have hp := (hmem p).1 (by simp [hex])
  have hq := (hmem q).1 (by simp [hex])
  have hUv : ∀ c ∈ U, φ c ≠ v := fun c hc e => hv ⟨c, hc, e⟩
  have hUx : ∀ c ∈ U, φ c ≠ x := fun c hc e => hx ⟨c, hc, e⟩
  have hUy : ∀ c ∈ U, φ c ≠ y := fun c hc e => hy ⟨c, hc, e⟩
  have hpu : p ≠ u := hp.1.ne'
  have hqu : q ≠ u := hq.1.ne'
  let f : W → V := fun w => if w = u then v else if w = p then y else if w = q then x else φ w
  have fu : f u = v := by simp [f]
  have fp : f p = y := by simp [f, hpu]
  have fq : f q = x := by simp [f, hqu, hpq.symm]
  have fU : ∀ c ∈ U, c ≠ u → f c = φ c := fun c hc hcu => by
    have h1 : c ≠ p := fun e => hp.2 (e ▸ hc)
    have h2 : c ≠ q := fun e => hq.2 (e ▸ hc)
    simp [f, hcu, h1, h2]
  have hA : ∀ d, d ∈ insert p (insert q U) → d = u ∨ d = p ∨ d = q ∨ (d ∈ U ∧ d ≠ u) := by
    intro d hd
    simp only [Finset.mem_insert] at hd
    tauto
  have hinj : Set.InjOn f (insert p (insert q U) : Finset W) := by
    intro c hc d hd h
    rcases hA c hc with rfl | rfl | rfl | ⟨hc1, hcu⟩ <;>
      rcases hA d hd with rfl | rfl | rfl | ⟨hd, hdu⟩
    · rfl
    · exact absurd (fu.symm.trans (h.trans fp)) hvy
    · exact absurd (fu.symm.trans (h.trans fq)) hvx.ne
    · exact absurd ((fU d hd hdu).symm.trans (h.symm.trans fu)) (hUv d hd)
    · exact absurd (fu.symm.trans (h.symm.trans fp)) hvy
    · rfl
    · exact absurd (fq.symm.trans (h.symm.trans fp)) hxy
    · exact absurd ((fU d hd hdu).symm.trans (h.symm.trans fp)) (hUy d hd)
    · exact absurd (fu.symm.trans (h.symm.trans fq)) hvx.ne
    · exact absurd (fq.symm.trans (h.trans fp)) hxy
    · rfl
    · exact absurd ((fU d hd hdu).symm.trans (h.symm.trans fq)) (hUx d hd)
    · exact absurd ((fU c hc1 hcu).symm.trans (h.trans fu)) (hUv c hc1)
    · exact absurd ((fU c hc1 hcu).symm.trans (h.trans fp)) (hUy c hc1)
    · exact absurd ((fU c hc1 hcu).symm.trans (h.trans fq)) (hUx c hc1)
    · exact hφ.injective ((fU c hc1 hcu).symm.trans (h.trans (fU d hd hdu)))
  have key := hStep_adj_of_partial (φ := φ) (G := G) (a₀ := u) (b₀ := p) hU hn
    (A := insert p (insert q U)) (fun c hc => by simp [hc]) f hinj (φ u)
    (fun c hc hcu => ⟨c, by simp [hc], fU c hc fun e => hcu (by rw [e])⟩)
    (by simp [hu]) (by simp) hp.1 ?_ ?_
  · rwa [fu, fp] at key
  · intro c hc d hd hcd e1 _
    by_cases hcu : c = u
    · subst hcu
      rcases hA d hd with rfl | rfl | rfl | ⟨hd, -⟩
      · exact absurd rfl hcd.ne
      · exact absurd ⟨rfl, rfl⟩ e1
      · rw [fu, fq]; exact hvx
      · exact absurd hcd (hlone d hd)
    · rw [fU c hc hcu]
      rcases hA d hd with rfl | rfl | rfl | ⟨hd, hdu⟩
      · exact absurd hcd.symm (hlone c hc)
      · rw [fp]; exact hφ.outer c hc y hy
      · rw [fq]; exact hφ.outer c hc x hx
      · rw [fU d hd hdu]; exact hφ.inner c hc d hd hcd
  · intro c hc d hd hcd w hw _
    by_cases hcu : c = u
    · subst hcu
      have : d ∈ exits T U c := (hmem d).2 ⟨hcd, fun h => hd (by simp [h])⟩
      rw [hex] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact absurd (by simp only [Finset.mem_insert]; tauto) hd
    · rw [fU c hc hcu]; exact hφ.outer c hc w hw

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- Let `U` be a set of vertices of a forest `T`, each with at least two exits. A vertex cover `C` of `T`
with at most `|U|` vertices equals `U`. -/
theorem cover_unique {W : Type*} [Fintype W] (T : SimpleGraph W) (hT : T.IsAcyclic) (U C : Finset W)
    (h2 : ∀ u ∈ U, 2 ≤ (exits T U u).card) (hC : T.IsVertexCover (C : Set W))
    (hcard : C.card ≤ U.card) : C = U := by
  classical
  have hsub : U ⊆ C := by
    by_contra hn
    have hD : (U \ C).Nonempty := Finset.sdiff_nonempty.2 hn
    have h3 := lem_tree_degree T hT (U \ C) (C \ U) hD
      (Finset.disjoint_left.2 fun a h h' => (Finset.mem_sdiff.1 h').2 (Finset.mem_sdiff.1 h).1) 2
      (fun a ha => by
        obtain ⟨haU, haC⟩ := Finset.mem_sdiff.1 ha
        refine ⟨exits T U a, fun b hb => ?_, h2 a haU, fun b hb => ?_⟩
        · obtain ⟨-, h4, h5⟩ := Finset.mem_filter.1 hb
          rcases hC h4 with h6 | h6
          · exact absurd (Finset.mem_coe.1 h6) haC
          · exact Finset.mem_sdiff.2 ⟨Finset.mem_coe.1 h6, h5⟩
        · exact (Finset.mem_filter.1 hb).2.1)
    have h7 := Finset.card_sdiff_add_card_inter U C
    have h8 := Finset.card_sdiff_add_card_inter C U
    rw [Finset.inter_comm] at h8
    omega
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- While nothing is joined outside, every copy uses the same cover. Let `T` be a tree with a vertex cover
`U` in which every vertex has at least two exits, framed by `φ` in `G`, and suppose no two vertices
outside `φ(U)` are adjacent in `G`. Let `ψ` be a copy of `T` through a pair `xy` with `x` or `y` in
`φ(U)`. Then `ψ(U) = φ(U)`. -/
theorem lem_rigid {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W) (hT : T.IsTree)
    (U : Finset W) (hU : T.IsVertexCover (U : Set W)) (h2 : ∀ u ∈ U, 2 ≤ (exits T U u).card)
    (φ : W → V) (G : SimpleGraph V) (hφ : IsFrame T U φ G)
    (hindep : ∀ v w, v ∉ φ '' (U : Set W) → w ∉ φ '' (U : Set W) → ¬ G.Adj v w)
    (x y : V) (hxy : x ∈ φ '' (U : Set W) ∨ y ∈ φ '' (U : Set W)) (ψ : W → V)
    (hψ : IsCopyThrough T G x y ψ) : ψ '' (U : Set W) = φ '' (U : Set W) := by
  classical
  obtain ⟨hinj, hadj, -⟩ := hψ
  have hmem : ∀ w, w ∈ Finset.univ.filter (fun w => ψ w ∈ φ '' (U : Set W)) ↔
      ψ w ∈ φ '' (U : Set W) := fun w => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hcov : T.IsVertexCover
      ((Finset.univ.filter fun w => ψ w ∈ φ '' (U : Set W) : Finset W) : Set W) := by
    intro a b hab
    rw [Finset.mem_coe, Finset.mem_coe, hmem, hmem]
    by_contra hn
    obtain ⟨ha, hb⟩ := not_or.1 hn
    rcases hadj a b hab with h | ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · exact hindep _ _ ha hb h
    · rw [h1] at ha
      rw [h2'] at hb
      exact hxy.elim ha hb
    · rw [h1] at ha
      rw [h2'] at hb
      exact hxy.elim hb ha
  have hcard : (Finset.univ.filter fun w => ψ w ∈ φ '' (U : Set W)).card ≤ U.card := by
    rw [← Finset.card_image_of_injective _ hinj]
    refine le_trans (Finset.card_le_card (t := U.image φ) fun v hv => ?_) Finset.card_image_le
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨u, hu, he⟩ := (hmem w).1 hw
    exact Finset.mem_image.2 ⟨u, Finset.mem_coe.1 hu, he⟩
  have hCU := cover_unique T hT.isAcyclic U _ h2 hcov hcard
  have hsub : U.image ψ ⊆ U.image φ := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    rw [← hCU] at hw
    obtain ⟨u, hu, he⟩ := (hmem w).1 hw
    exact Finset.mem_image.2 ⟨u, Finset.mem_coe.1 hu, he⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hφ.injective])
  rw [← Finset.coe_image, ← Finset.coe_image, heq]

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- The number of rounds when some cover vertex has exactly two exits. Let `T` be a tree with a ranked cover
`(U, r)`, all ranks at most `ρ`, in which every vertex has at least two exits, and has a leaf exit or no
neighbour in `U`; and let some vertex of `U` have exactly two exits and no neighbour in `U`. Suppose
the process of the induced graph `T[U]`, on its own vertex set and from any start graph that contains
`T[U]`, stops within `M` rounds. Then on any host with at least `2|T|` vertices the `T`-process stops
within `5 + 2ρ + M` rounds, and within `4 + 2ρ + M` rounds if some vertex of `U` has a leaf exit and no
neighbour in `U`. -/
theorem lem_bald_rounds {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W) (hT : T.IsTree)
    (U : Finset W) (r : W → ℕ) (hU : IsRankedCover T U r) (ρ : ℕ) (hρ : ∀ u ∈ U, r u ≤ ρ)
    (h2 : ∀ u ∈ U, 2 ≤ (exits T U u).card)
    (hkind : ∀ u ∈ U, HasLeafExit T U u ∨ IsLoneIn T U u)
    (hbald : ∃ u ∈ U, (exits T U u).card = 2 ∧ IsLoneIn T U u) (M : ℕ)
    (hM : ∀ H : SimpleGraph (U : Set W), T.induce (U : Set W) ≤ H →
      FMS1.runningTime (T.induce (U : Set W)) H ≤ M)
    (hn : 2 * Fintype.card W ≤ Fintype.card V) (G : SimpleGraph V) :
    FMS1.runningTime T G ≤ 5 + 2 * ρ + M ∧
      ((∃ c ∈ U, HasLeafExit T U c ∧ IsLoneIn T U c) → FMS1.runningTime T G ≤ 4 + 2 * ρ + M) := by
  classical
  rcases Nat.eq_zero_or_pos (FMS1.runningTime T G) with h0 | h0
  · exact ⟨by omega, fun _ => by omega⟩
  obtain ⟨φ, hinj, hφ⟩ := exists_copy_of_pos h0
  obtain ⟨u₀, hu₀, hu₀2, hu₀l⟩ := hbald
  have hW2 : 2 ≤ Fintype.card W := hu₀2 ▸ Finset.card_le_univ _
  have hn' : Fintype.card W < Fintype.card V := by omega
  have hF1 : IsFrame T U φ (FMS1.hProcess T G (1 + 2 * ρ)) :=
    (lem_spread T U r hU ρ hρ G 1 φ hinj hφ).2 hn'
  have hF : ∀ j, 1 + 2 * ρ ≤ j → IsFrame T U φ (FMS1.hProcess T G j) := fun j hj =>
    hF1.mono (hProcess_monotone T G hj)
  have hspread : ∀ j, 1 + 2 * ρ ≤ j → ∀ v x y, v ∉ φ '' (U : Set W) → x ∉ φ '' (U : Set W) →
      y ∉ φ '' (U : Set W) → v ≠ y → (FMS1.hProcess T G j).Adj v x →
      (FMS1.hProcess T G (j + 1)).Adj v y := by
    intro j hj v x y hv hx hy hvy hvx
    by_cases hxy : x = y
    · exact hProcess_monotone T G (Nat.le_succ j) (hxy ▸ hvx)
    rw [hProcess_succ]
    exact lem_outside_spread T U hU.cover hn' φ _ (hF j hj) u₀ hu₀ hu₀2 hu₀l v x y hv hx hy hvy
      hxy hvx
  -- phase 1: an edge outside `φ(U)` at time `2 + 2ρ + M`
  have hP1 : (∀ j < 4 + 2 * ρ + M, FMS1.hProcess T G j ≠ FMS1.hProcess T G (j + 1)) →
      ∃ x y, x ∉ φ '' (U : Set W) ∧ y ∉ φ '' (U : Set W) ∧
        (FMS1.hProcess T G (2 + 2 * ρ + M)).Adj x y := by
    intro hne
    obtain ⟨j, hj1, hj2, hj | ⟨x, y, ψ, hxy, hnadj, hψ, himg⟩⟩ :=
      lem_cover_rounds T U hU.cover hn'.le φ G _ hF1 M hM
    · exact absurd hj (hne j (by omega))
    by_contra hno
    push Not at hno
    refine himg (lem_rigid T hT U hU.cover h2 φ _ (hF j hj1) (fun v w hv hw h =>
      hno v w hv hw (hProcess_monotone T G (by omega) h)) x y ?_ ψ hψ)
    by_contra hout
    push Not at hout
    refine hno x y hout.1 hout.2 (hProcess_monotone T G (show j + 1 ≤ _ by omega) ?_)
    rw [hProcess_succ]
    exact hψ.hStep_adj
  -- phase 2: a full vertex, then the outside is a clique
  have hP2 : (∀ j < 4 + 2 * ρ + M, FMS1.hProcess T G j ≠ FMS1.hProcess T G (j + 1)) →
      (∃ z, IsFullOutside U φ (FMS1.hProcess T G (3 + 2 * ρ + M)) z) ∧
      ∀ v w, v ∉ φ '' (U : Set W) → w ∉ φ '' (U : Set W) → v ≠ w →
        (FMS1.hProcess T G (4 + 2 * ρ + M)).Adj v w := by
    intro hne
    obtain ⟨x, y, hx, hy, hxy⟩ := hP1 hne
    have e3 : 3 + 2 * ρ + M = 2 + 2 * ρ + M + 1 := by omega
    have e4 : 4 + 2 * ρ + M = 3 + 2 * ρ + M + 1 := by omega
    have hfull : IsFullOutside U φ (FMS1.hProcess T G (3 + 2 * ρ + M)) x := by
      refine ⟨hx, fun w hw => ?_⟩
      by_cases hwU : w ∈ φ '' (U : Set W)
      · obtain ⟨a, ha, rfl⟩ := hwU
        exact ((hF _ (by omega)).outer a ha x hx).symm
      · rw [e3]
        exact hspread _ (by omega) x y w hx hy hwU hw.symm hxy
    refine ⟨⟨x, hfull⟩, fun v w hv hw hvw => ?_⟩
    rw [e4]
    by_cases hvx : v = x
    · subst hvx
      exact hProcess_monotone T G (Nat.le_succ _) (hfull.2 w hvw.symm)
    · exact hspread _ (by omega) v x w hv hx hw hvw (hfull.2 v hvx).symm
  have hpair : ∀ z, IsFullOutside U φ (FMS1.hProcess T G (3 + 2 * ρ + M)) z →
      ∀ a ∈ U, ∀ b ∈ U, a ≠ b → (HasLeafExit T U a ∨
        (IsLoneIn T U a ∧ ∃ c ∈ U, HasLeafExit T U c ∧ IsLoneIn T U c)) →
      (FMS1.hProcess T G (4 + 2 * ρ + M)).Adj (φ a) (φ b) := by
    intro z hz a ha b hb hab h
    have e4 : 4 + 2 * ρ + M = 3 + 2 * ρ + M + 1 := by omega
    rw [e4, hProcess_succ]
    exact lem_pair T U hU.cover hn' φ _ (hF _ (by omega)) z hz a b ha hb hab h
  constructor
  · refine runningTime_le_of_forall_ne fun hne => ?_
    obtain ⟨⟨z, hz⟩, hO⟩ := hP2 fun j hj => hne j (by omega)
    have e5 : 5 + 2 * ρ + M = 4 + 2 * ρ + M + 1 := by omega
    have hle := hProcess_monotone T G (show 4 + 2 * ρ + M ≤ 5 + 2 * ρ + M by omega)
    refine (hF _ (by omega)).eq_top (fun a ha b hb hab => ?_) fun v w hv hw hvw =>
      hle (hO v w hv hw hvw)
    by_cases hla : HasLeafExit T U a
    · exact hle (hpair z hz a ha b hb hab (Or.inl hla))
    · rw [e5, hProcess_succ]
      have hmem : ∀ v, v ∈ (U.image φ)ᶜ → v ∉ φ '' (U : Set W) := by
        intro v hv h
        rw [← Finset.coe_image] at h
        exact Finset.mem_compl.1 hv h
      refine hStep_adj_of_hub hT hW2 (hinj.ne hab) (U.image φ)ᶜ
        (fun v hv => (hF _ (by omega)).outer a ha v (hmem v hv))
        (fun h => Finset.mem_compl.1 h (Finset.mem_image_of_mem φ hb))
        (fun v hv w hw hvw => hO v w (hmem v hv) (hmem w hw) hvw) ?_
      have h1 := Finset.card_add_card_compl (U.image φ)
      have h2 : (U.image φ).card ≤ U.card := Finset.card_image_le
      have h3 : U.card ≤ Fintype.card W := Finset.card_le_univ U
      omega
  · intro hc
    refine runningTime_le_of_forall_ne fun hne => ?_
    obtain ⟨⟨z, hz⟩, hO⟩ := hP2 hne
    refine (hF _ (by omega)).eq_top (fun a ha b hb hab => ?_) hO
    exact hpair z hz a ha b hb hab ((hkind a ha).imp_right fun h => ⟨h, hc⟩)

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- The bound when some two consecutive spine vertices are leafless. Let the first and the last of the
`k ≥ 2` spine vertices of the caterpillar `Cat k l` on `t` vertices have a leaf, not in case H, and let
the distance back to the last hairy spine vertex be at least 2 somewhere. Then its process on any graph
with `n ≥ 2t` vertices has running time at most `t - 1`. (That `Cat k l` is a tree is true for all
these `k`, `l`; it is a hypothesis here because it comes for free from the abstract caterpillar.) -/
theorem lem_cat_k1 (k : ℕ) (l : ℕ → ℕ) (hk : 2 ≤ k) (h0 : 1 ≤ l 0) (h1 : 1 ≤ l (k - 1))
    (hT : (Cat k l).IsTree) (hH : ¬ CaseH k l) (hgap : ∃ i < k, 2 ≤ gap l i)
    (n : ℕ) (hn : 2 * Fintype.card (CatVert k l) ≤ n) (G : SimpleGraph (Fin n)) :
    FMS1.runningTime (Cat k l) G + 1 ≤ Fintype.card (CatVert k l) := by
  classical
  obtain ⟨hU, hr⟩ := lem_cat_cover k l hk h0 h1
  -- a cover vertex without a leaf
  have hbald : ∃ b : Fin k, 2 ≤ gap l b ∧ Even (gap l b) := by
    obtain ⟨i, hi, hg⟩ := hgap
    have h := half_gap_le_baldCount (l := l) (⟨i, hi⟩ : Fin k)
    have hpos : 0 < baldCount k l := by
      simp only at h
      omega
    obtain ⟨b, hb⟩ := Finset.card_pos.1 hpos
    exact ⟨b, (Finset.mem_filter.1 hb).2⟩
  obtain ⟨b, hb2, hbe⟩ := hbald
  obtain ⟨hblone, hbex⟩ := bald_exits h1 hH b hb2 hbe
  have hbU := (inl_mem_catCover (l := l) b).2 hbe
  have hble := gap_le l b
  have hblt := b.isLt
  have hbne : ∀ j, 1 ≤ l j → b.val ≠ j := by
    intro j hj e
    have := gap_of_hairy hj
    rw [← e] at this
    omega
  have hbk := hbne _ h1
  have hrounds := fun M hM => lem_bald_rounds (Cat k l) hT (catCover k l) (catRank l) hU
    (1 + baldCount k l) (fun u hu => (hr u hu).2)
    (fun u hu => by
      obtain ⟨i, rfl, he⟩ := exists_of_mem_catCover hu
      rcases hairy_or_two_le h0 he with h | h
      · exact (three_le_exits hH i h).trans' (by omega)
      · exact (bald_exits h1 hH i h he).2.ge)
    (fun u hu => by
      obtain ⟨i, rfl, he⟩ := exists_of_mem_catCover hu
      rcases hairy_or_two_le h0 he with h | h
      · exact Or.inl (cat_hasLeafExit i h)
      · exact Or.inr (bald_exits h1 hH i h he).1)
    ⟨_, hbU, hbex, hblone⟩ M hM (by rwa [Fintype.card_fin]) G
  have hcount := lem_edge_count (Cat k l) hT (catCover k l) hU.cover
  have hsum := sum_exits_ge h1 hH
  have hmem : ∀ i : Fin k, 1 ≤ l i → (Sum.inl i : CatVert k l) ∈ catCover k l := by
    intro i hi
    rw [inl_mem_catCover, gap_of_hairy hi]
    exact Even.zero
  have ha := hmem ⟨0, by omega⟩ h0
  have hz := hmem ⟨k - 1, by omega⟩ h1
  by_cases hE : ∃ u v, ((Cat k l).induce (catCover k l : Set (CatVert k l))).Adj u v
  · obtain ⟨P, hP⟩ := lem_cat_blocks k l
    obtain ⟨hA, hB⟩ := hrounds 4 fun H hle => (lem_forest_rounds _ P hP H hle).2 hE
      ⟨⟨_, hbU⟩, fun v hv => hblone v.1 v.2 hv⟩
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, huv⟩ := hE
    have hpos : 0 < ((Cat k l).induce (catCover k l : Set (CatVert k l))).edgeSet.ncard :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv⟩
    have huv' : (Cat k l).Adj u v := huv
    by_cases hL : ∃ c ∈ catCover k l, HasLeafExit (Cat k l) (catCover k l) c ∧
        IsLoneIn (Cat k l) (catCover k l) c
    · have hA' := hB hL
      have h3 : 3 ≤ hairyCount k l := by
        obtain ⟨i, rfl, hi⟩ := exists_of_mem_catCover hu
        obtain ⟨j, rfl, hj⟩ := exists_of_mem_catCover hv
        have hli := hairy_of_cover_adj h0 h1 hH hi hv huv'
        have hlj := hairy_of_cover_adj h0 h1 hH hj hu huv'.symm
        have hij := (cat_adj_spine _ _).1 huv'
        have hi' := i.isLt
        have hj' := j.isLt
        have hS : ∀ m, 1 ≤ l m → m < k → m ≠ 0 → m ≠ k - 1 → 3 ≤ hairyCount k l := by
          intro m hm hmk hm0 hm1
          have h := card_le_hairyCount (k := k) (l := l) {0, m, k - 1} (by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact ⟨by omega, h0⟩
            · exact ⟨hmk, hm⟩
            · exact ⟨by omega, h1⟩)
          rwa [Finset.card_eq_three.2 ⟨0, m, k - 1, by omega, by omega, by omega, rfl⟩] at h
        by_cases hc : i.val ≠ 0 ∧ i.val ≠ k - 1
        · exact hS i hli hi' hc.1 hc.2
        · exact hS j hlj hj' (by omega) (by omega)
      omega
    · have h4 : 4 ≤ hairyCount k l := by
        have hnb : ∀ i : Fin k, 1 ≤ l i → ∃ j : Fin k, 1 ≤ l j ∧
            (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
          intro i hi
          by_contra hno
          refine hL ⟨_, hmem i hi, cat_hasLeafExit i hi, fun c hc hadj => hno ?_⟩
          obtain ⟨j, rfl, hj⟩ := exists_of_mem_catCover hc
          exact ⟨j, hairy_of_cover_adj h0 h1 hH hj (hmem i hi) hadj.symm,
            (cat_adj_spine _ _).1 hadj⟩
        obtain ⟨p, hp, hp'⟩ := hnb ⟨0, by omega⟩ h0
        obtain ⟨q, hq, hq'⟩ := hnb ⟨k - 1, by omega⟩ h1
        simp only at hp' hq'
        have hpb := hbne _ hp
        have hqb := hbne _ hq
        have hqk := q.isLt
        have h := card_le_hairyCount (k := k) (l := l) {0, p.val, q.val, k - 1} (by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact ⟨by omega, h0⟩
          · exact ⟨p.isLt, hp⟩
          · exact ⟨q.isLt, hq⟩
          · exact ⟨by omega, h1⟩)
        rwa [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.card_eq_three.2 ⟨p.val, q.val, k - 1, by omega, by omega, by omega, rfl⟩] at h
      omega
  · have hbot : (Cat k l).induce (catCover k l : Set (CatVert k l)) = ⊥ := by
      ext u v
      rw [bot_adj, iff_false]
      exact fun h => hE ⟨u, v, h⟩
    have hA := (hrounds 0 fun H _ => by rw [hbot, runningTime_bot]).2
      ⟨_, ha, cat_hasLeafExit _ h0, fun c hc hadj => hE ⟨⟨_, ha⟩, ⟨c, hc⟩, hadj⟩⟩
    have h2 := card_le_hairyCount (k := k) (l := l) {0, k - 1} (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨by omega, h0⟩
      · exact ⟨by omega, h1⟩)
    rw [Finset.card_pair (by omega)] at h2
    omega

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- `Cat 1 l` is a star. -/
theorem cat_one_iso (l : ℕ → ℕ) :
    Nonempty (Cat 1 l ≃g completeBipartiteGraph (Fin 1) (Fin (l 0))) := by
  let e : (Σ i : Fin 1, Fin (l i)) ≃ Fin (l 0) := Equiv.uniqueSigma (fun i : Fin 1 => Fin (l i))
  refine ⟨⟨Equiv.sumCongr (Equiv.refl _) e, ?_⟩⟩
  rintro (i | x) (j | y)
  · have := i.2; have := j.2
    simp [Cat, catAdj]
  · simp [Cat, catAdj, Subsingleton.elim y.1 i]
  · simp [Cat, catAdj, Subsingleton.elim x.1 j]
  · simp [Cat, catAdj]

end EveryCaterpillar

end

section

open EveryCaterpillar
open SimpleGraph

theorem solution {W : Type*} [Fintype W] (T : SimpleGraph W) (hT : IsCaterpillar T) :
    Conj1AtTwoT T := by
  obtain ⟨k, hk⟩ := hT
  obtain ⟨l, h0, h1, ⟨e⟩⟩ := lem_cat_iso T k hk
  obtain ⟨v, hv⟩ := hk
  have hcard : Fintype.card W = Fintype.card (CatVert k l) := Fintype.card_congr e.toEquiv
  have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.2 ⟨v ⟨0, hv.one_le⟩⟩
  have hTree : (Cat k l).IsTree := (e.isTree_iff).1 hv.isTree
  intro n hn
  suffices h : ∀ G : SimpleGraph (Fin n), FMS1.runningTime T G ≤ Fintype.card W - 1 by
    have := maxRunningTime_le h
    omega
  intro G
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl : k = 1 := by have := hv.one_le; omega
    obtain ⟨e'⟩ := cat_one_iso l
    have hc : Fintype.card W = 1 + l 0 := by
      rw [hcard, Fintype.card_congr e'.toEquiv]; simp
    rw [runningTime_congr_iso (e.trans e') G]
    have h2 := lem_star (1 + l 0) (by omega) n
    rw [Nat.add_sub_cancel_left] at h2
    rw [hc, Nat.add_sub_cancel_left]
    exact (Finset.le_sup' (fun G => FMS1.runningTime _ G) (Finset.mem_univ G)).trans h2
  · rw [runningTime_congr_iso e G]
    rw [hcard] at hn ⊢
    have : FMS1.runningTime (Cat k l) G + 1 ≤ Fintype.card (CatVert k l) := by
      by_cases hH : CaseH k l
      · exact lem_cat_h k l hk2 h0 h1 hTree hH n hn G
      by_cases hg : ∀ i < k, gap l i ≤ 1
      · exact lem_cat_f2 k l hk2 h0 h1 hTree hH hg n hn G
      · push Not at hg
        exact lem_cat_k1 k l hk2 h0 h1 hTree hH hg n hn G
    omega

end
