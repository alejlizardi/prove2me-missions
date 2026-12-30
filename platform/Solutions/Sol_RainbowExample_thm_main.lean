import Definitions.Def_PerryRainbow_Basic
import Definitions.Def_PerryRainbow_Tower
import Definitions.Def_RainbowExample_C0
import Definitions.Def_RainbowExample_TowerWalk
import Theorems.Thm_RainbowExample_lem_nowalk
import Theorems.Thm_RainbowExample_thm_eighteen
import Theorems.Thm_RainbowExample_thm_towers
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup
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

end RainbowExample

end

section

namespace RainbowExample

open PerryRainbow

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

end RainbowExample

end

section

namespace RainbowExample

open PerryRainbow Filter

/-- Every vertex of `G_j` has `2j+1` neighbours. -/
theorem tower_degree (j : ℕ) (hj : 1 ≤ j) (v : TowerVertex j) :
    ((tower j).neighborSet v).ncard = 2 * j + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have key : ∀ g : TowerColour (k + 1) → TowerVertex (k + 1), Function.Injective g →
      (tower (k + 1)).neighborSet v = Set.range g →
      ((tower (k + 1)).neighborSet v).ncard = 2 * (k + 1) + 1 := by
    intro g hg hr
    rw [hr, ← Set.image_univ, Set.ncard_image_of_injective _ hg, Set.ncard_univ,
      Nat.card_eq_fintype_card, count_colours]
  rcases v with x | y
  · refine key (fun c => Sum.inr (towerStep c x))
      (fun c c' h => count_step_inj c c' x (Sum.inr_injective h)) ?_
    ext w
    rcases w with z | z
    · exact ⟨fun h => h.elim, fun ⟨c, hc⟩ => by simp at hc⟩
    · exact ⟨fun ⟨c, hc⟩ => ⟨c, congrArg Sum.inr hc⟩, fun ⟨c, hc⟩ => ⟨c, Sum.inr_injective hc⟩⟩
  · have hinj : ∀ c : TowerColour (k + 1), Function.Injective (towerStep c) := by
      intro c x x' h
      exact Sum.inl_injective (towerJoins_unique c (Sum.inr (towerStep c x')) (Sum.inl x)
        (Sum.inl x') h rfl)
    have hsurj : ∀ c : TowerColour (k + 1), ∃ x, towerStep c x = y :=
      fun c => Finite.surjective_of_injective (hinj c) y
    choose g hg using hsurj
    refine key (fun c => Sum.inl (g c)) (fun c c' h => ?_) ?_
    · have h' : g c = g c' := Sum.inl_injective h
      refine count_step_inj c c' (g c) ?_
      rw [hg c, h', hg c']
    · ext w
      rcases w with z | z
      · exact ⟨fun ⟨c, hc⟩ => ⟨c, congrArg Sum.inl (hinj c ((hg c).trans hc.symm))⟩,
          fun ⟨c, hc⟩ => ⟨c, by rw [← Sum.inl_injective hc]; exact hg c⟩⟩
      · exact ⟨fun h => h.elim, fun ⟨c, hc⟩ => by simp at hc⟩

end RainbowExample

end

section

open RainbowExample
open PerryRainbow Filter

theorem solution :
    (∀ j : ℕ, 1 ≤ j →
      (2 * j + 1) * 3 ^ j ≤ f (2 * 3 ^ j) ∧
      (∀ (c c' : TowerColour j) (x : Fin j → ZMod 3), towerStep c x = towerStep c' x → c = c') ∧
      (∀ v : TowerVertex j, ((tower j).neighborSet v).ncard = 2 * j + 1) ∧
      ∃ C : Sym2 (TowerVertex j) → TowerColour j,
        (∀ (c : TowerColour j) (x : Fin j → ZMod 3),
          C s(Sum.inl x, Sum.inr (towerStep c x)) = c) ∧
        IsProper (tower j) C ∧ NoRainbowCycle (tower j) C) ∧
    ((1 / Real.logb 2 3 : ℝ) : EReal) ≤
      limsup (fun j : ℕ => (((f (2 * 3 ^ j) : ℝ) /
        (((2 * 3 ^ j : ℕ) : ℝ) * Real.logb 2 ((2 * 3 ^ j : ℕ) : ℝ)) : ℝ) : EReal)) atTop ∧
    ((1 / Real.logb 2 3 : ℝ) : EReal) ≤
      limsup (fun n : ℕ => (((f n : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)) : ℝ) : EReal)) atTop ∧
    ((0.6309 : ℝ) ≤ 1 / Real.logb 2 3 ∧ 1 / Real.logb 2 3 < (0.6310 : ℝ)) ∧
    45 ≤ f 18 ∧ c0 * 18 * Real.logb 2 18 < 45 := by
  obtain ⟨h1, h2, h3, -, ⟨h4, h5⟩, -⟩ := thm_towers
  obtain ⟨h6, h7, -, -⟩ := thm_eighteen
  refine ⟨fun j hj => ⟨h1 j hj, fun c c' x => count_step_inj c c' x, tower_degree j hj, ?_⟩,
    h2, h3, ⟨by norm_num at h4 ⊢; linarith, by norm_num at h5 ⊢; linarith⟩, h6, ?_⟩
  · obtain ⟨C, hC, hp, hr⟩ := tower_colouring j hj (lem_nowalk j hj)
    exact ⟨C, fun c x => count_step_inj _ c x (hC (Sum.inl x) (Sum.inr (towerStep c x)) ⟨c, rfl⟩), hp, hr⟩
  · have hlog : 0 < Real.logb 2 18 := Real.logb_pos (by norm_num) (by norm_num)
    rw [lt_div_iff₀ (by positivity)] at h7
    linarith

end
