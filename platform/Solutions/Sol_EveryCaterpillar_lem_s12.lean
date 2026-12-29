import Definitions.Def_Cycbp_Basic
import Definitions.Def_EveryCaterpillar_S12
import Definitions.Def_FMS1_HProcess
import Definitions.Def_FMS1_MaxRunningTime
import Definitions.Def_FMS1_RunningTime
import Theorems.Thm_FMS1_StepBridge_copyCount_lt_iff
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Order.Lattice.Nat
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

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

/-- A bound on the running time from every start graph bounds the maximum running time. -/
theorem maxRunningTime_le {T : SimpleGraph W} {n m : ℕ}
    (h : ∀ G : SimpleGraph (Fin n), FMS1.runningTime T G ≤ m) : FMS1.maxRunningTime T n ≤ m :=
  Finset.sup'_le _ _ fun G _ => h G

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

/-- If a round changes `G`, the next graph contains a copy of `T`. -/
theorem exists_copy_of_hStep_ne (T : SimpleGraph W) (G : SimpleGraph V)
    (h : G ≠ FMS1.hStep T G) : ∃ f : W ↪ V, T.map f ≤ FMS1.hStep T G := by
  obtain ⟨x, y, hxy, hn⟩ : ∃ x y, (FMS1.hStep T G).Adj x y ∧ ¬ G.Adj x y := by
    by_contra hno
    push Not at hno
    exact h (le_antisymm (le_hStep T G) fun x y hxy => hno x y hxy)
  obtain ⟨f, hf, hadj, -⟩ := (hStep_adj_iff T G hxy.ne hn).1 hxy
  refine ⟨⟨f, hf⟩, (map_le_iff_le_comap _ _ _).2 fun a b hab => ?_⟩
  show (FMS1.hStep T G).Adj (f a) (f b)
  rcases hadj a b hab with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact le_hStep T G h
  · rw [h1, h2]; exact hxy
  · rw [h1, h2]; exact hxy.symm

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

variable {V W : Type*} [Fintype V]

/-- One round is monotone: if `G` is a subgraph of `G'` on the same vertex set, then `G_1` is a
subgraph of `G'_1`, because a copy of `T` in `G + e` is a copy of `T` in `G' + e`. -/
theorem hStep_mono_start (T : SimpleGraph W) {G G' : SimpleGraph V} (h : G ≤ G') :
    FMS1.hStep T G ≤ FMS1.hStep T G' := by
  intro x y hxy
  by_cases h' : G'.Adj x y
  · exact le_hStep T G' h'
  · obtain ⟨f, hf, hadj, he⟩ := (hStep_adj_iff T G hxy.ne fun hG => h' (h hG)).1 hxy
    exact (hStep_adj_iff T G' hxy.ne h').2
      ⟨f, hf, fun a b hab => (hadj a b hab).imp_left fun hG => h hG, he⟩

/-- Monotonicity of the process: if `G` is a subgraph of `G'` on the same vertex set, then `G_i`
is a subgraph of `G'_i` for every `i`. -/
theorem hProcess_mono_start (T : SimpleGraph W) {G G' : SimpleGraph V} (h : G ≤ G') (i : ℕ) :
    FMS1.hProcess T G i ≤ FMS1.hProcess T G' i := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [hProcess_succ, hProcess_succ]
    exact hStep_mono_start T ih

end EveryCaterpillar

end

section

namespace EveryCaterpillar

open SimpleGraph

/-- The edges of `S(1,2)`, written out. -/
theorem s12_adj {a b : Fin 5} (h : S12.Adj a b) :
    (a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0) ∨
    (a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1) ∨ (a = 1 ∧ b = 4 ∨ a = 4 ∧ b = 1) := by
  simpa [S12, Sym2.eq_iff] using h.1

/-- Five different vertices give an injective map. -/
theorem s12_inj {V : Type*} {a b l m m' : V} (h : [a, b, l, m, m'].Nodup) :
    Function.Injective ![a, b, l, m, m'] := by
  have e : ![a, b, l, m, m'] = [a, b, l, m, m'].get := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact List.nodup_iff_injective_get.1 h

/-- If `ab`, `bm`, `bm'` are edges, one round of the `S(1,2)`-process joins `a` to `l`. -/
theorem s12_leaf_a {V : Type*} [Fintype V] {G : SimpleGraph V} {a b l m m' : V}
    (h : [a, b, l, m, m'].Nodup) (h1 : G.Adj a b) (h2 : G.Adj b m) (h3 : G.Adj b m') :
    (FMS1.hStep S12 G).Adj a l := by
  refine hStep_adj_of_copy S12 G ![a, b, l, m, m'] (s12_inj h) (fun i j hij => ?_)
    ⟨0, 2, by simp [S12], rfl, rfl⟩
  rcases s12_adj hij with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact Or.inl h1
  · exact Or.inl h1.symm
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inl h2
  · exact Or.inl h2.symm
  · exact Or.inl h3
  · exact Or.inl h3.symm

/-- If `ab`, `al`, `bm'` are edges, one round of the `S(1,2)`-process joins `b` to `m`. -/
theorem s12_leaf_b {V : Type*} [Fintype V] {G : SimpleGraph V} {a b l m m' : V}
    (h : [a, b, l, m, m'].Nodup) (h1 : G.Adj a b) (h2 : G.Adj a l) (h3 : G.Adj b m') :
    (FMS1.hStep S12 G).Adj b m := by
  refine hStep_adj_of_copy S12 G ![a, b, l, m, m'] (s12_inj h) (fun i j hij => ?_)
    ⟨1, 3, by simp [S12], rfl, rfl⟩
  rcases s12_adj hij with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact Or.inl h1
  · exact Or.inl h1.symm
  · exact Or.inl h2
  · exact Or.inl h2.symm
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inl h3
  · exact Or.inl h3.symm

/-- The four edges of the placed copy. -/
theorem s12_map_adj {V : Type*} (f : Fin 5 ↪ V) :
    (S12.map f).Adj (f 0) (f 1) ∧ (S12.map f).Adj (f 0) (f 2) ∧
    (S12.map f).Adj (f 1) (f 3) ∧ (S12.map f).Adj (f 1) (f 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine SimpleGraph.map_adj_apply.2 ?_ <;> simp [S12]

/-- `F_1` contains `K({A, B}, W)`. -/
theorem s12_round_one {V : Type*} [Fintype V] (f : Fin 5 ↪ V) (w : V)
    (hw : w ∉ Set.range f) :
    (FMS1.hStep S12 (S12.map f)).Adj (f 0) w ∧ (FMS1.hStep S12 (S12.map f)).Adj (f 1) w := by
  obtain ⟨h01, h02, h13, h14⟩ := s12_map_adj f
  have hi : ∀ i, f i ≠ w := fun i h => hw ⟨i, h⟩
  have hi' : ∀ i, w ≠ f i := fun i => (hi i).symm
  constructor
  · exact s12_leaf_a (b := f 1) (m := f 3) (m' := f 4) (by simp [hi, hi']) h01 h13 h14
  · exact s12_leaf_b (a := f 0) (l := f 2) (m' := f 4) (by simp [hi, hi']) h01 h02 h14

/-- Outside five vertices of at least seven there is one different from a given `w`. -/
theorem s12_other {n : ℕ} (hn : 7 ≤ n) (f : Fin 5 ↪ Fin n) (w : Fin n) :
    ∃ w', w' ∉ Set.range f ∧ w' ≠ w := by
  have hc : (insert w (Finset.univ.map f)).card < (Finset.univ : Finset (Fin n)).card := by
    refine (Finset.card_insert_le _ _).trans_lt ?_
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨w', -, h⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  refine ⟨w', fun ⟨i, hi⟩ => h ?_, fun he => h ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨i, Finset.mem_univ _, hi⟩)
  · exact he ▸ Finset.mem_insert_self _ _

/-- `F_2 = K_n`: every pair, with the copy of the source. -/
theorem s12_round_two {n : ℕ} (hn : 7 ≤ n) (f : Fin 5 ↪ Fin n) :
    FMS1.hStep S12 (FMS1.hStep S12 (S12.map f)) = ⊤ := by
  have hle := le_hStep S12 (S12.map f)
  have hW := s12_round_one f
  obtain ⟨h01, h02, h13, h14⟩ := s12_map_adj f
  replace h01 := hle h01
  replace h02 := hle h02
  replace h13 := hle h13
  replace h14 := hle h14
  generalize FMS1.hStep S12 (S12.map f) = G at *
  have hG := le_hStep S12 G
  -- a pair inside the copy
  have hff : ∀ i j, i < j → (FMS1.hStep S12 G).Adj (f i) (f j) := by
    obtain ⟨w, hw, -⟩ := s12_other hn f (f 0)
    obtain ⟨w', hw', hne⟩ := s12_other hn f w
    have hi : ∀ i, f i ≠ w := fun i h => hw ⟨i, h⟩
    have hi' : ∀ i, f i ≠ w' := fun i h => hw' ⟨i, h⟩
    obtain ⟨hA, hB⟩ := hW w hw
    obtain ⟨hA', hB'⟩ := hW w' hw'
    have p03 : (FMS1.hStep S12 G).Adj (f 0) (f 3) :=
      s12_leaf_a (b := f 1) (m := w) (m' := w') (by simp [hi, hi', hne.symm]) h01 hB hB'
    have p04 : (FMS1.hStep S12 G).Adj (f 0) (f 4) :=
      s12_leaf_a (b := f 1) (m := w) (m' := w') (by simp [hi, hi', hne.symm]) h01 hB hB'
    have p12 : (FMS1.hStep S12 G).Adj (f 1) (f 2) :=
      s12_leaf_a (b := f 0) (m := w) (m' := w') (by simp [hi, hi', hne.symm]) h01.symm hA hA'
    have p23 : (FMS1.hStep S12 G).Adj (f 2) (f 3) :=
      s12_leaf_a (b := f 0) (m := w) (m' := w') (by simp [hi, hi', hne.symm]) h02.symm hA hA'
    have p24 : (FMS1.hStep S12 G).Adj (f 2) (f 4) :=
      s12_leaf_a (b := f 0) (m := w) (m' := w') (by simp [hi, hi', hne.symm]) h02.symm hA hA'
    have p34 : (FMS1.hStep S12 G).Adj (f 3) (f 4) :=
      s12_leaf_a (b := f 1) (m := w) (m' := w') (by simp [hi, hi', hne.symm]) h13.symm hB hB'
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | exact hG h01
      | exact hG h02
      | exact hG h13
      | exact hG h14
      | exact p03
      | exact p04
      | exact p12
      | exact p23
      | exact p24
      | exact p34
  -- a pair between `W` and the copy
  have hwf : ∀ w, w ∉ Set.range f → ∀ i, (FMS1.hStep S12 G).Adj w (f i) := by
    intro w hw i
    obtain ⟨w', hw', hne⟩ := s12_other hn f w
    have hi : ∀ i, w ≠ f i := fun i h => hw ⟨i, h.symm⟩
    have hi' : ∀ i, f i ≠ w' := fun i h => hw' ⟨i, h⟩
    obtain ⟨hA, hB⟩ := hW w hw
    obtain ⟨hA', hB'⟩ := hW w' hw'
    by_cases h0 : i = 0
    · subst h0; exact hG hA.symm
    by_cases h1 : i = 1
    · subst h1; exact hG hB.symm
    exact s12_leaf_a (b := f 0) (m := f 1) (m' := w')
      (by simp [hi, hi', hne.symm, h1, Ne.symm h0]) hA.symm h01 hA'
  refine top_le_iff.1 fun x y hxy => ?_
  have hxy : x ≠ y := hxy
  by_cases hx : x ∈ Set.range f
  · by_cases hy : y ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      rcases lt_trichotomy i j with h | h | h
      · exact hff i j h
      · exact absurd (congrArg f h) hxy
      · exact (hff j i h).symm
    · obtain ⟨i, rfl⟩ := hx
      exact (hwf y hy i).symm
  · by_cases hy : y ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hy
      exact hwf x hx j
    · have hi : ∀ i, x ≠ f i := fun i h => hx ⟨i, h.symm⟩
      have hi' : ∀ i, f i ≠ y := fun i h => hy ⟨i, h⟩
      have hi'' : ∀ i, y ≠ f i := fun i => (hi' i).symm
      exact s12_leaf_a (b := f 1) (m := f 3) (m' := f 4)
        (by simp [hi, hi', hi'', hxy]) (hW x hx).2.symm h13 h14

end EveryCaterpillar

end

section

open EveryCaterpillar
open SimpleGraph

theorem solution (n : ℕ) (hn : 7 ≤ n) :
    FMS1.maxRunningTime S12 n ≤ 3 ∧
    ∀ f : Fin 5 ↪ Fin n,
      (∀ w : Fin n, w ∉ Set.range f →
        (FMS1.hProcess S12 (S12.map f) 1).Adj (f 0) w ∧
        (FMS1.hProcess S12 (S12.map f) 1).Adj (f 1) w) ∧
      FMS1.hProcess S12 (S12.map f) 2 = ⊤ := by
  have h2 : ∀ G : SimpleGraph (Fin n), FMS1.hProcess S12 G 2 =
      FMS1.hStep S12 (FMS1.hStep S12 G) := fun G => rfl
  refine ⟨maxRunningTime_le fun G => ?_, fun f => ⟨s12_round_one f, ?_⟩⟩
  · by_cases h : G = FMS1.hStep S12 G
    · exact (runningTime_le_of_eq (j := 0) h).trans (Nat.zero_le 3)
    · obtain ⟨f, hf⟩ := exists_copy_of_hStep_ne S12 G h
      refine runningTime_le_of_eq_top (top_le_iff.1 ?_)
      have hm := hProcess_mono_start S12 hf 2
      rw [h2, s12_round_two hn f] at hm
      exact hm
  · rw [h2]
    exact s12_round_two hn f

end
