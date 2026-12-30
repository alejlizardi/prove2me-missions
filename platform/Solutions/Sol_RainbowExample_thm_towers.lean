import Definitions.Def_PerryRainbow_Basic
import Definitions.Def_PerryRainbow_Tower
import Definitions.Def_RainbowExample_C0
import Definitions.Def_RainbowExample_TowerWalk
import Theorems.Thm_RainbowExample_lem_nowalk
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

section

namespace RainbowExample

open Filter Topology

/-- `G_j` has `2j+1` colours for `j ≥ 1`. -/
theorem count_colours (k : ℕ) :
    Fintype.card (PerryRainbow.TowerColour (k + 1)) = 2 * (k + 1) + 1 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_succ]
  have h0 : (∑ y : ZMod 3, if (((0 : Fin (k + 1)), y).1 : ℕ) = 0 ∨ ((0 : Fin (k + 1)), y).2 = 1 ∨
      ((0 : Fin (k + 1)), y).2 = -1 then 1 else 0) = 3 := by
    simp [ZMod.card]
  have h1 : ∀ i : Fin k, (∑ y : ZMod 3, if ((i.succ, y).1 : ℕ) = 0 ∨ (i.succ, y).2 = 1 ∨
      (i.succ, y).2 = -1 then 1 else 0) = 2 := by
    intro i
    simp only [Fin.val_succ, Nat.succ_ne_zero, false_or]
    decide
  rw [h0, Finset.sum_congr rfl (fun i _ => h1 i)]
  simp
  ring

/-- Two different colours never join the same pair of vertices. -/
theorem count_step_inj {j : ℕ} (c c' : PerryRainbow.TowerColour j) (x : Fin j → ZMod 3)
    (h : PerryRainbow.towerStep c x = PerryRainbow.towerStep c' x) : c = c' := by
  have key : ∀ d d' : PerryRainbow.TowerColour j,
      PerryRainbow.towerStep d x = PerryRainbow.towerStep d' x → ¬ d.1.1 < d'.1.1 := by
    intro d d' hd hlt
    have h1 := congrFun hd d'.1.1
    simp only [PerryRainbow.towerStep, not_lt_of_gt hlt, hlt.ne', lt_irrefl, if_true,
      if_false] at h1
    have h2 : d'.1.2 = 0 := by simpa using h1
    rcases d'.2 with h3 | h3 | h3
    · have : (d.1.1 : ℕ) < d'.1.1 := hlt
      omega
    · rw [h2] at h3; exact absurd h3 (by decide)
    · rw [h2] at h3; exact absurd h3 (by decide)
  have he : c.1.1 = c'.1.1 := le_antisymm (not_lt.1 (key c' c h.symm)) (not_lt.1 (key c c' h))
  have h1 := congrFun h c.1.1
  simp only [PerryRainbow.towerStep, he, lt_irrefl, if_true, if_false] at h1
  exact Subtype.ext (Prod.ext he (add_left_cancel h1))

/-- `G_j` has `(2j+1) 3^j` edges for `j ≥ 1`: one for each colour and each vertex on the left. -/
theorem count_edges (j : ℕ) (hj : 1 ≤ j) :
    (PerryRainbow.tower j).edgeSet.ncard = (2 * j + 1) * 3 ^ j := by
  let f : PerryRainbow.TowerColour j × (Fin j → ZMod 3) → Sym2 (PerryRainbow.TowerVertex j) :=
    fun p => s(Sum.inl p.2, Sum.inr (PerryRainbow.towerStep p.1 p.2))
  have hf : Function.Injective f := by
    rintro ⟨c, x⟩ ⟨c', x'⟩ h
    simp only [f, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and,
      or_false] at h
    obtain ⟨rfl, h⟩ := h
    rw [count_step_inj c c' x h]
  have hr : (PerryRainbow.tower j).edgeSet = Set.range f := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet]
      constructor
      · intro h
        rcases a with x | x <;> rcases b with y | y
        · exact h.elim
        · obtain ⟨c, hc⟩ := h
          exact ⟨(c, x), by simp only [f, hc]⟩
        · obtain ⟨c, hc⟩ := h
          exact ⟨(c, y), by simp only [f, hc]; exact Sym2.eq_swap⟩
        · exact h.elim
      · rintro ⟨⟨c, x⟩, h⟩
        rw [← SimpleGraph.mem_edgeSet, ← h]
        exact ⟨c, rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [hr, ← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_prod, count_colours]
  simp [ZMod.card]

/-- `84/53 < log2 3 < 233/147`. -/
theorem count_log_bounds : (84 / 53 : ℝ) < Real.logb 2 3 ∧ Real.logb 2 3 < 233 / 147 := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have a : Real.log ((2 : ℝ) ^ 84) < Real.log ((3 : ℝ) ^ 53) :=
    Real.log_lt_log (by positivity) (by norm_num)
  have b : Real.log ((3 : ℝ) ^ 147) < Real.log ((2 : ℝ) ^ 233) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at a b
  push_cast at a b
  rw [Real.logb, lt_div_iff₀ h2, div_lt_iff₀ h2]
  constructor <;> linarith

theorem lem_count :
    (∀ j : ℕ, 1 ≤ j →
      Nat.card (PerryRainbow.TowerVertex j) = 2 * 3 ^ j ∧
      (PerryRainbow.tower j).edgeSet.ncard = (2 * j + 1) * 3 ^ j ∧
      ((2 * (j : ℝ) + 1) * 3 ^ j) / ((2 * 3 ^ j) * Real.logb 2 (2 * 3 ^ j)) =
        (2 * (j : ℝ) + 1) / (2 * (1 + (j : ℝ) * Real.logb 2 3))) ∧
    StrictMonoOn (fun j : ℕ => (2 * (j : ℝ) + 1) / (2 * (1 + (j : ℝ) * Real.logb 2 3)))
      (Set.Ici 1) ∧
    Tendsto (fun j : ℕ => (2 * (j : ℝ) + 1) / (2 * (1 + (j : ℝ) * Real.logb 2 3))) atTop
      (𝓝 (1 / Real.logb 2 3)) ∧
    |(2 * 1 + 1) / (2 * (1 + 1 * Real.logb 2 3)) - 0.5803| < 0.00005 ∧
    |(2 * 2 + 1) / (2 * (1 + 2 * Real.logb 2 3)) - 0.5995| < 0.00005 ∧
    |(2 * 3 + 1) / (2 * (1 + 3 * Real.logb 2 3)) - 0.6082| < 0.00005 ∧
    |(2 * 4 + 1) / (2 * (1 + 4 * Real.logb 2 3)) - 0.6131| < 0.00005 := by
  obtain ⟨hl, hu⟩ := count_log_bounds
  have hlog : ∀ j : ℕ, Real.logb 2 (2 * 3 ^ j) = 1 + (j : ℝ) * Real.logb 2 3 := by
    intro j
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
  refine ⟨fun j hj => ⟨?_, count_edges j hj, ?_⟩, ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_sum]
    simp [ZMod.card]
    ring
  · rw [hlog]
    have h3 : (3 : ℝ) ^ j ≠ 0 := by positivity
    rw [show (2 * (3 : ℝ) ^ j) * (1 + (j : ℝ) * Real.logb 2 3) =
      (2 * (1 + (j : ℝ) * Real.logb 2 3)) * 3 ^ j by ring, mul_div_mul_right _ _ h3]
  generalize Real.logb 2 3 = L at hl hu
  have hL : 0 < L := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a _ b _ hab
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    show (2 * (a : ℝ) + 1) / (2 * (1 + (a : ℝ) * L)) < (2 * (b : ℝ) + 1) / (2 * (1 + (b : ℝ) * L))
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (sub_pos.2 hab') (show (0 : ℝ) < 2 - L by linarith)]
  · have hi : Tendsto (fun j : ℕ => ((j : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun j : ℕ => (2 + ((j : ℝ))⁻¹) / (2 * (((j : ℝ))⁻¹ + L))) atTop
        (𝓝 ((2 + 0) / (2 * (0 + L)))) :=
      (hi.const_add 2).div ((hi.add_const L).const_mul 2) (by positivity)
    have h2 : (2 + 0) / (2 * (0 + L)) = 1 / L := by field_simp; ring
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    field_simp
  all_goals
    rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ (by positivity),
      div_lt_iff₀ (by positivity)]
    constructor <;> norm_num <;> linarith

end RainbowExample

end

section

namespace RainbowExample

open PerryRainbow

/-- A graph pulled back along an injective map keeps a proper colouring without rainbow cycle. -/
theorem rainbowFree_comap {V W : Type*} (G : SimpleGraph V) (g : W → V)
    (hg : Function.Injective g) (h : RainbowFree G) : RainbowFree (G.comap g) := by
  obtain ⟨c, h1, h2⟩ := h
  refine ⟨fun e => c (e.map g), ?_, ?_⟩
  · intro u v w huv huw hc
    exact hg (h1 huv huw hc)
  · intro v p hp hr
    let φ : G.comap g →g G := ⟨g, fun h => h⟩
    refine h2 (p.map φ) (hp.map (f := φ) hg) ?_
    unfold IsRainbow at hr ⊢
    rw [SimpleGraph.Walk.edges_map, List.map_map]
    exact hr

/-- A graph on `n` vertices of any type, with a proper colouring without rainbow cycle, has at most
`f n` edges. -/
theorem ncard_le_f {V : Type*} [Finite V] (G : SimpleGraph V) (h : RainbowFree G) (n : ℕ)
    (hn : Nat.card V = n) : G.edgeSet.ncard ≤ f n := by
  let e : Fin n ≃ V := (Finite.equivFinOfCardEq hn).symm
  have hb : BddAbove {m : ℕ | ∃ H : SimpleGraph (Fin n), RainbowFree H ∧ H.edgeSet.ncard = m} := by
    refine ⟨Nat.card (Sym2 (Fin n)), ?_⟩
    rintro m ⟨H, -, rfl⟩
    exact Set.ncard_le_card _
  refine le_csSup hb ⟨G.comap e, rainbowFree_comap G e e.injective h, ?_⟩
  exact Nat.card_congr (SimpleGraph.Iso.comap e G).mapEdgeSet

/-- A colour joins a vertex to at most one other vertex. -/
theorem towerJoins_unique {j : ℕ} (c : TowerColour j) (u v w : TowerVertex j)
    (h : towerJoins c u v) (h' : towerJoins c u w) : v = w := by
  rcases u with x | x <;> rcases v with y | y <;> rcases w with z | z <;>
    simp only [towerJoins] at h h'
  · rw [← h, ← h']
  · congr 1
    funext l
    have h1 := congrFun (h.trans h'.symm) l
    simp only [towerStep] at h1
    split_ifs at h1
    · exact neg_injective h1
    · exact add_right_cancel h1
    · exact h1

/-- If no nonempty closed walk of `G_j` has pairwise different colours, then the colouring
of `G_j` by its own colours is proper and has no rainbow cycle. -/
theorem tower_colouring (j : ℕ) (hj : 1 ≤ j)
    (hno : ∀ (v : TowerVertex j) (p : (tower j).Walk v v) (cs : List (TowerColour j)),
      IsWalkColours p cs → 1 ≤ p.length → ¬ cs.Nodup) :
    ∃ C : Sym2 (TowerVertex j) → TowerColour j,
      (∀ u v, (tower j).Adj u v → towerJoins (C s(u, v)) u v) ∧
      IsProper (tower j) C ∧ NoRainbowCycle (tower j) C := by
  have hex : ∀ e : Sym2 (TowerVertex j), ∃ c : TowerColour j,
      ∀ u v, e = s(u, v) → (tower j).Adj u v → towerJoins c u v := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      by_cases hab : (tower j).Adj a b
      · have h0 : ∃ c : TowerColour j, towerJoins c a b ∧ towerJoins c b a := by
          rcases a with x | x <;> rcases b with y | y
          · exact hab.elim
          · obtain ⟨c, hc⟩ := hab
            exact ⟨c, hc, hc⟩
          · obtain ⟨c, hc⟩ := hab
            exact ⟨c, hc, hc⟩
          · exact hab.elim
        obtain ⟨c, h1, h2⟩ := h0
        refine ⟨c, fun u v he _ => ?_⟩
        rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h1
        · exact h2
      · refine ⟨⟨(⟨0, hj⟩, 0), Or.inl rfl⟩, fun u v he huv => (hab ?_).elim⟩
        rw [← SimpleGraph.mem_edgeSet, he]
        exact huv
  choose k hk using hex
  refine ⟨k, fun u v huv => hk _ u v rfl huv, ?_, ?_⟩
  · intro u v w huv huw hc
    have h1 := hk _ u v rfl huv
    rw [hc] at h1
    exact towerJoins_unique _ u v w h1 (hk _ u w rfl huw)
  · intro v p hp hr
    refine hno v p (p.edges.map k) ?_ (by have := hp.three_le_length; omega) hr
    unfold IsWalkColours SimpleGraph.Walk.edges
    rw [List.map_map, List.forall₂_map_right_iff, List.forall₂_same]
    intro d _
    exact hk _ d.fst d.snd rfl d.adj

/-- The same colouring with natural numbers as colours. -/
theorem tower_rainbowFree (j : ℕ) (hj : 1 ≤ j)
    (hno : ∀ (v : TowerVertex j) (p : (tower j).Walk v v) (cs : List (TowerColour j)),
      IsWalkColours p cs → 1 ≤ p.length → ¬ cs.Nodup) : RainbowFree (tower j) := by
  obtain ⟨C, -, h1, h2⟩ := tower_colouring j hj hno
  refine ⟨fun e => (Fintype.equivFin (TowerColour j) (C e) : ℕ), ?_, ?_⟩
  · intro u v w huv huw hc
    exact h1 huv huw ((Fintype.equivFin _).injective (Fin.ext hc))
  · intro v p hp hr
    refine h2 p hp ?_
    unfold IsRainbow at hr ⊢
    refine List.Nodup.of_map (fun c => (Fintype.equivFin (TowerColour j) c : ℕ)) ?_
    rw [List.map_map]
    exact hr

/-- `f(2 * 3^j) ≥ (2j+1) 3^j`, from the claim that `G_j` has no closed walk with pairwise different
colours. -/
theorem tower_le_f (j : ℕ) (hj : 1 ≤ j)
    (hno : ∀ (v : TowerVertex j) (p : (tower j).Walk v v) (cs : List (TowerColour j)),
      IsWalkColours p cs → 1 ≤ p.length → ¬ cs.Nodup) : (2 * j + 1) * 3 ^ j ≤ f (2 * 3 ^ j) := by
  rw [← count_edges j hj]
  exact ncard_le_f _ (tower_rainbowFree j hj hno) _ (lem_count.1 j hj).1

end RainbowExample

end

section

namespace RainbowExample

set_option exponentiation.threshold 4000 in
/-- `1054/665 < log2 3 < 3647/2301`. -/
theorem log_bounds_fine : (1054 / 665 : ℝ) < Real.logb 2 3 ∧ Real.logb 2 3 < 3647 / 2301 := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have a : Real.log ((2 : ℝ) ^ 1054) < Real.log ((3 : ℝ) ^ 665) :=
    Real.log_lt_log (by positivity) (by norm_num)
  have b : Real.log ((3 : ℝ) ^ 2301) < Real.log ((2 : ℝ) ^ 3647) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at a b
  push_cast at a b
  rw [Real.logb, lt_div_iff₀ h2, div_lt_iff₀ h2]
  constructor <;> linarith

/-- `log2 6 = 1 + log2 3`. -/
theorem logb_six : Real.logb 2 6 = 1 + Real.logb 2 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.logb_mul (by norm_num) (by norm_num),
    Real.logb_self_eq_one (by norm_num)]

/-- The decimals of `c0`. -/
theorem c0_bounds : (0.580279 : ℝ) ≤ c0 ∧ c0 < (0.580280 : ℝ) := by
  obtain ⟨hl, hu⟩ := log_bounds_fine
  rw [c0, logb_six]
  have h : (0 : ℝ) < 2 * (1 + Real.logb 2 3) := by linarith
  rw [le_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> linarith

/-- The decimals of `1 / log2 3`. -/
theorem inv_log_bounds :
    (0.630929 : ℝ) ≤ 1 / Real.logb 2 3 ∧ 1 / Real.logb 2 3 < (0.630930 : ℝ) := by
  obtain ⟨hl, hu⟩ := log_bounds_fine
  have h : (0 : ℝ) < Real.logb 2 3 := by linarith
  rw [le_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> linarith

end RainbowExample

end

section

open RainbowExample
open PerryRainbow Filter

theorem solution :
    (∀ j : ℕ, 1 ≤ j → (2 * j + 1) * 3 ^ j ≤ f (2 * 3 ^ j)) ∧
    ((1 / Real.logb 2 3 : ℝ) : EReal) ≤
      limsup (fun j : ℕ => (((f (2 * 3 ^ j) : ℝ) /
        (((2 * 3 ^ j : ℕ) : ℝ) * Real.logb 2 ((2 * 3 ^ j : ℕ) : ℝ)) : ℝ) : EReal)) atTop ∧
    ((1 / Real.logb 2 3 : ℝ) : EReal) ≤
      limsup (fun n : ℕ => (((f n : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)) : ℝ) : EReal)) atTop ∧
    c0 < 1 / Real.logb 2 3 ∧
    ((0.630929 : ℝ) ≤ 1 / Real.logb 2 3 ∧ 1 / Real.logb 2 3 < (0.630930 : ℝ)) ∧
    ((0.580279 : ℝ) ≤ c0 ∧ c0 < (0.580280 : ℝ)) := by
  have hf : ∀ j : ℕ, 1 ≤ j → (2 * j + 1) * 3 ^ j ≤ f (2 * 3 ^ j) :=
    fun j hj => tower_le_f j hj (lem_nowalk j hj)
  have h1 : ((1 / Real.logb 2 3 : ℝ) : EReal) ≤
      limsup (fun j : ℕ => (((f (2 * 3 ^ j) : ℝ) /
        (((2 * 3 ^ j : ℕ) : ℝ) * Real.logb 2 ((2 * 3 ^ j : ℕ) : ℝ)) : ℝ) : EReal)) atTop := by
    have ht := (continuous_coe_real_ereal.tendsto _).comp lem_count.2.2.1
    rw [← ht.limsup_eq]
    refine limsup_le_limsup ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hr := (lem_count.1 j hj).2.2
    simp only [Function.comp_apply]
    rw [EReal.coe_le_coe_iff, ← hr]
    push_cast
    have hle : (2 * (j : ℝ) + 1) * 3 ^ j ≤ (f (2 * 3 ^ j) : ℝ) := by exact_mod_cast hf j hj
    have hlog : 0 ≤ Real.logb 2 (2 * (3 : ℝ) ^ j) := by
      refine Real.logb_nonneg (by norm_num) ?_
      have : (1 : ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
      linarith
    exact div_le_div_of_nonneg_right hle (by positivity)
  refine ⟨hf, h1, ?_, ?_, inv_log_bounds, c0_bounds⟩
  · have ht : Tendsto (fun j : ℕ => 2 * 3 ^ j) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 3)).const_mul_atTop' (by norm_num)
    exact h1.trans (limsup_le_limsup_of_le (u := fun n : ℕ =>
      (((f n : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)) : ℝ) : EReal)) ht)
  · have h2 := c0_bounds.2
    have h3 := inv_log_bounds.1
    norm_num at h2 h3 ⊢
    linarith

end
