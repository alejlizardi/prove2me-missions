import PerryRainbow.Defs.Tower
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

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
