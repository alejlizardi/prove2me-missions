import RainbowExample.Defs.TowerWalk
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

namespace RainbowExample

open PerryRainbow

/-- The coordinates of a vertex, without its side. -/
def coords {j : ℕ} (v : TowerVertex j) : Fin j → ZMod 3 := Sum.elim id id v

/-- The sign of the side: `1` on side `L`, `-1` on side `R`. -/
def sideSign {j : ℕ} (v : TowerVertex j) : ZMod 3 := Sum.elim (fun _ => 1) (fun _ => -1) v

/-- The signed sum of the shifts of level `i` along a list of colours, first step with sign `+`. -/
def signedSum {j : ℕ} (i : Fin j) : List (TowerColour j) → ZMod 3
  | [] => 0
  | c :: cs => (if c.1.1 = i then c.1.2 else 0) +
      (if i < c.1.1 then signedSum i cs else -signedSum i cs)

theorem levelCount_cons {j : ℕ} (i : Fin j) (c : TowerColour j) (cs : List (TowerColour j)) :
    levelCount i (c :: cs) = levelCount i cs + if c.1.1 = i then 1 else 0 := by
  simp [levelCount, List.countP_cons]

theorem higherCount_cons {j : ℕ} (i : Fin j) (c : TowerColour j) (cs : List (TowerColour j)) :
    higherCount i (c :: cs) = higherCount i cs + if i < c.1.1 then 1 else 0 := by
  simp [higherCount, List.countP_cons]

theorem lowerCount_cons {j : ℕ} (i : Fin j) (c : TowerColour j) (cs : List (TowerColour j)) :
    lowerCount i (c :: cs) = lowerCount i cs + if c.1.1 ≤ i then 1 else 0 := by
  simp [lowerCount, List.countP_cons]

/-- One step changes the side and the coordinate `i` as the source says. -/
theorem step_coord {j : ℕ} (c : TowerColour j) (u v : TowerVertex j) (h : towerJoins c u v)
    (i : Fin j) : sideSign v = -sideSign u ∧
      (if i < c.1.1 then -coords v i else coords v i) =
        coords u i + sideSign u * (if c.1.1 = i then c.1.2 else 0) := by
  rcases u with x | x <;> rcases v with y | y <;> simp only [towerJoins] at h
  all_goals
    subst h
    refine ⟨by simp [sideSign], ?_⟩
    rcases lt_trichotomy i c.1.1 with h | h | h
    · simp [coords, sideSign, towerStep, h, h.ne']
    · simp [coords, sideSign, towerStep, h]
    · simp [coords, sideSign, towerStep, h.not_gt, h.ne, h.ne']

/-- The coordinate `i` and the side at the end of a walk. -/
theorem walk_coord {j : ℕ} (i : Fin j) {u v : TowerVertex j} (p : (tower j).Walk u v) :
    ∀ cs : List (TowerColour j), IsWalkColours p cs →
      cs.length = p.length ∧ sideSign v = (-1) ^ cs.length * sideSign u ∧
      (-1) ^ higherCount i cs * coords v i = coords u i + sideSign u * signedSum i cs := by
  induction p with
  | nil =>
    intro cs h
    simp only [IsWalkColours, SimpleGraph.Walk.darts_nil, List.forall₂_nil_left_iff] at h
    subst h
    simp [higherCount, signedSum]
  | cons hadj p ih =>
    intro cs h
    simp only [IsWalkColours, SimpleGraph.Walk.darts_cons, List.forall₂_cons_left_iff] at h
    obtain ⟨c, cs', hc, hcs, rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := ih cs' hcs
    obtain ⟨h4, h5⟩ := step_coord c _ _ hc i
    refine ⟨by simp [h1], ?_, ?_⟩
    · rw [h2, h4, List.length_cons, pow_succ]; ring
    · rw [higherCount_cons, signedSum]
      rw [h4] at h3
      by_cases hl : i < c.1.1
      · simp only [hl, if_true] at h5 ⊢
        rw [pow_add]; linear_combination -h3 + h5
      · simp only [hl, if_false] at h5 ⊢
        rw [pow_add]; linear_combination h3 + h5

/-- The recursive signed sum is the sum of the source. -/
theorem signedSum_eq {j : ℕ} (i : Fin j) (cs : List (TowerColour j)) :
    signedSum i cs = ∑ t : Fin cs.length, (if (cs.get t).1.1 = i then
        (cs.get t).1.2 * (-1) ^ (t : ℕ) * (-1) ^ higherCount i (cs.take t) else 0) := by
  induction cs with
  | nil => simp [signedSum]
  | cons c cs ih =>
    have key : ∀ t : Fin cs.length, (if ((c :: cs).get t.succ).1.1 = i then
        ((c :: cs).get t.succ).1.2 * (-1) ^ (t.succ : ℕ) *
          (-1) ^ higherCount i ((c :: cs).take t.succ) else 0) =
        (if i < c.1.1 then 1 else -1) * (if (cs.get t).1.1 = i then
          (cs.get t).1.2 * (-1) ^ (t : ℕ) * (-1) ^ higherCount i (cs.take t) else 0) := by
      intro t
      have hg : (c :: cs).get t.succ = cs.get t := rfl
      rw [hg, Fin.val_succ, List.take_succ_cons, higherCount_cons]
      split_ifs <;> ring
    have e := Fin.sum_univ_succ (n := cs.length) (fun t : Fin (c :: cs).length =>
      (if ((c :: cs).get t).1.1 = i then ((c :: cs).get t).1.2 * (-1) ^ (t : ℕ) *
          (-1) ^ higherCount i ((c :: cs).take t) else (0 : ZMod 3)))
    refine Eq.trans ?_ e.symm
    rw [Finset.sum_congr rfl (fun t _ => key t), ← Finset.mul_sum, ← ih, signedSum]
    have h0 : (c :: cs).get 0 = c := rfl
    rw [h0]
    congr 1
    · simp [higherCount]
    · split_ifs <;> ring

theorem lower_add_higher {j : ℕ} (i : Fin j) (cs : List (TowerColour j)) :
    lowerCount i cs + higherCount i cs = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [lowerCount_cons, higherCount_cons, List.length_cons, ← ih]
    rcases le_or_gt c.1.1 i with h | h
    · simp only [h, h.not_gt, if_true, if_false]; omega
    · simp only [h, h.not_ge, if_true, if_false]; omega

end RainbowExample
