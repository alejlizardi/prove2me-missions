import Mathlib.Combinatorics.SimpleGraph.Maps
import FMS1.Defs.MaxRunningTime
import EveryCaterpillar.Defs.S12
import EveryCaterpillar.Support.StepCopy
import EveryCaterpillar.Support.MonoStart
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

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

/-- Lemma S12, with the lone-copy facts. Let `n ≥ 7`.

* `M_{S(1,2)}(n) ≤ 3`: the `S(1,2)`-process on any graph with `n` vertices stops within 3 rounds.
* Let `f` place the five vertices of `S(1,2)` at five different vertices of `[n]`, in any way. Then
  `F = S12.map f` is the lone copy `T_1 + (n - 5) K_1`: its edges are the four edges of the placed
  copy, and the other `n - 5` vertices, which form the set `W` (the complement of the range of
  `f`), are isolated. With `A = f 0` and `B = f 1` the images of the two spine vertices, and
  `F_i` the `S(1,2)`-process started at `F_0 = F`:
  * `F_1` contains `K({A, B}, W)`: both `A` and `B` are adjacent in `F_1` to every `w` in `W`;
  * `F_2 = K_n`, the complete graph on `[n]`.

The source takes `F` inside the first graph `G_1` of a process. `F_1` and `F_2` depend on `F`
only, so the facts are stated for every placement of the copy, without `G_1`. -/
theorem lem_s12 (n : ℕ) (hn : 7 ≤ n) :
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

end EveryCaterpillar
