import Definitions.Def_PerryRainbow_Basic
import Definitions.Def_PerryRainbow_Tower
import Definitions.Def_RainbowExample_C0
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

namespace RainbowExample

open PerryRainbow Filter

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
    45 ≤ f 18 ∧ c0 * 18 * Real.logb 2 18 < 45 := by sorry

end RainbowExample
