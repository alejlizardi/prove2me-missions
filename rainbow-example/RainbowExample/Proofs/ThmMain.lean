import PerryRainbow.Defs.Tower
import RainbowExample.Defs.C0
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup
import RainbowExample.Proofs.LemNowalk
import RainbowExample.Proofs.ThmTowers
import RainbowExample.Proofs.ThmEighteen
import RainbowExample.Support.TowerFree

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

theorem thm_main :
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

end RainbowExample
