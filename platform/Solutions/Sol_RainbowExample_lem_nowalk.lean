import Definitions.Def_PerryRainbow_Tower
import Definitions.Def_RainbowExample_TowerWalk
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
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

section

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

end

section

namespace RainbowExample

open PerryRainbow

/-- The steps of level `> i`, counted level by level. -/
theorem higherCount_eq_sum {j : ℕ} (i : Fin j) (cs : List (TowerColour j)) :
    higherCount i cs = ∑ k ∈ Finset.Ioi i, levelCount k cs := by
  induction cs with
  | nil => simp [higherCount, levelCount]
  | cons c cs ih =>
    simp only [higherCount_cons, levelCount_cons, Finset.sum_add_distrib, ← ih,
      Finset.sum_ite_eq, Finset.mem_Ioi]

/-- Without steps of level `i` the signed sum is `0`. -/
theorem signedSum_of_zero {j : ℕ} (i : Fin j) (cs : List (TowerColour j))
    (h : levelCount i cs = 0) : signedSum i cs = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [levelCount_cons] at h
    have hc : ¬ c.1.1 = i := by intro hc; simp [hc] at h
    have h' := ih (by omega)
    simp [signedSum, hc, h']

/-- With one step of level `i`, whose shift is not `0`, the signed sum is not `0`. -/
theorem signedSum_of_one {j : ℕ} (i : Fin j) (cs : List (TowerColour j))
    (h : levelCount i cs = 1) (hs : ∀ c ∈ cs, c.1.1 = i → c.1.2 ≠ 0) :
    signedSum i cs ≠ 0 := by
  induction cs with
  | nil => simp [levelCount] at h
  | cons c cs ih =>
    rw [levelCount_cons] at h
    by_cases hc : c.1.1 = i
    · have h0 := signedSum_of_zero i cs (by simpa [hc] using h)
      simpa [signedSum, hc, h0] using hs c List.mem_cons_self hc
    · have h1 := ih (by simpa [hc] using h) fun d hd => hs d (List.mem_cons_of_mem _ hd)
      rw [signedSum, if_neg hc, zero_add]
      split_ifs
      · exact h1
      · exact neg_ne_zero.mpr h1

/-- With different colours, a level is used at most as often as it has shifts. -/
theorem levelCount_le_card {j : ℕ} (i : Fin j) (cs : List (TowerColour j)) (hnd : cs.Nodup)
    (S : Finset (ZMod 3)) (hS : ∀ c ∈ cs, c.1.1 = i → c.1.2 ∈ S) :
    levelCount i cs ≤ S.card := by
  rw [levelCount, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hnd.filter _)]
  refine Finset.card_le_card_of_injOn (fun c => c.1.2) ?_ ?_
  · intro c hc
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hc
    exact hS c hc.1 hc.2
  · intro c hc d hd hcd
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hc hd
    exact Subtype.ext (Prod.ext (hc.2.trans hd.2.symm) hcd)

/-- Step (1) of the proof of the Claim. In a nonempty closed walk in `G_j` with pairwise different
colours, every level is used an even number of times, and at most twice. (The Claim says that there
is no such walk; this is a step of its proof by contradiction.) -/
theorem lem_levels (j : ℕ) (v : TowerVertex j) (p : (tower j).Walk v v)
    (cs : List (TowerColour j)) (hcs : IsWalkColours p cs) (hp : 1 ≤ p.length)
    (hnd : cs.Nodup) (i : Fin j) :
    Even (levelCount i cs) ∧ levelCount i cs ≤ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = j - (i : ℕ) := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing i with
  | _ m ih =>
    have hhigh : Even (higherCount i cs) := by
      rw [higherCount_eq_sum]
      refine Finset.even_sum _ fun k hk => (ih (j - (k : ℕ)) ?_ k rfl).1
      have h1 : i < k := Finset.mem_Ioi.mp hk
      rw [Fin.lt_def] at h1
      have h2 := k.2
      omega
    obtain ⟨-, hside, hco⟩ := walk_coord i p cs hcs
    have hss : sideSign v * sideSign v = 1 := by
      rcases v with x | x <;> simp [sideSign]
    by_cases h0 : (i : ℕ) = 0
    · have hlen : Even cs.length := by
        rcases Nat.even_or_odd cs.length with h | h
        · exact h
        · exfalso
          rw [h.neg_one_pow] at hside
          have h2 : (1 : ZMod 3) = -1 := by
            linear_combination sideSign v * hside - 2 * hss
          exact absurd h2 (by decide)
      have hlow : lowerCount i cs = levelCount i cs := by
        refine List.countP_congr fun c _ => ?_
        simp only [decide_eq_true_eq, Fin.le_def, Fin.ext_iff]
        omega
      have hadd := lower_add_higher i cs
      have h3 := levelCount_le_card i cs hnd Finset.univ fun _ _ _ => Finset.mem_univ _
      have h4 : (Finset.univ : Finset (ZMod 3)).card = 3 := by decide
      rw [hlow] at hadd
      rw [h4] at h3
      rw [Nat.even_iff] at hlen hhigh ⊢
      omega
    · have hs : ∀ c ∈ cs, c.1.1 = i → c.1.2 = 1 ∨ c.1.2 = -1 := by
        intro c _ hc
        rcases c.2 with h | h
        · exact absurd (hc ▸ h) h0
        · exact h
      have h3 := levelCount_le_card i cs hnd {1, -1} fun c hc h => by
        simpa using hs c hc h
      have h4 : ({1, -1} : Finset (ZMod 3)).card = 2 := by decide
      have h1 : levelCount i cs ≠ 1 := by
        intro h1
        refine signedSum_of_one i cs h1 (fun c hc h => ?_) ?_
        · rcases hs c hc h with h | h <;> rw [h] <;> decide
        · rw [hhigh.neg_one_pow] at hco
          linear_combination -sideSign v * hco - signedSum i cs * hss
      rw [h4] at h3
      rw [Nat.even_iff]
      omega

end RainbowExample

end

section

namespace RainbowExample

open PerryRainbow

/-- If no level below `i` occurs and level `i` occurs once, the signed sum is the shift of a colour
of level `i` in the list. -/
theorem signedSum_low_one {j : ℕ} (i : Fin j) (cs : List (TowerColour j))
    (hlow : ∀ c ∈ cs, i ≤ c.1.1) (h : levelCount i cs = 1) :
    ∃ c ∈ cs, c.1.1 = i ∧ signedSum i cs = c.1.2 := by
  induction cs with
  | nil => simp [levelCount] at h
  | cons c cs ih =>
    rw [levelCount_cons] at h
    by_cases hc : c.1.1 = i
    · have h0 := signedSum_of_zero i cs (by simpa [hc] using h)
      exact ⟨c, List.mem_cons_self, hc, by simp [signedSum, hc, h0]⟩
    · obtain ⟨d, hd, hdi, hsd⟩ := ih (fun d hd => hlow d (List.mem_cons_of_mem _ hd))
        (by simpa [hc] using h)
      have hlt : i < c.1.1 := lt_of_le_of_ne (hlow c List.mem_cons_self) (Ne.symm hc)
      exact ⟨d, List.mem_cons_of_mem _ hd, hdi, by
        rw [signedSum, if_neg hc, if_pos hlt, zero_add, hsd]⟩

/-- Step (3): if no level below `i` occurs, level `i` occurs twice and the colours are different,
the signed sum is not `0`. -/
theorem signedSum_low_two {j : ℕ} (i : Fin j) (cs : List (TowerColour j)) (hnd : cs.Nodup)
    (hlow : ∀ c ∈ cs, i ≤ c.1.1) (h : levelCount i cs = 2) : signedSum i cs ≠ 0 := by
  induction cs with
  | nil => simp [levelCount] at h
  | cons c cs ih =>
    rw [levelCount_cons] at h
    have hlow' : ∀ d ∈ cs, i ≤ d.1.1 := fun d hd => hlow d (List.mem_cons_of_mem _ hd)
    obtain ⟨hn, hnd'⟩ := List.nodup_cons.mp hnd
    by_cases hc : c.1.1 = i
    · obtain ⟨d, hd, hdi, hsd⟩ := signedSum_low_one i cs hlow' (by simpa [hc] using h)
      have hnlt : ¬ i < c.1.1 := by rw [hc]; exact lt_irrefl i
      rw [signedSum, if_pos hc, if_neg hnlt, hsd]
      intro h0
      have he : c.1.2 = d.1.2 := by linear_combination h0
      exact hn ((Subtype.ext (Prod.ext (hc.trans hdi.symm) he) : c = d) ▸ hd)
    · have hlt : i < c.1.1 := lt_of_le_of_ne (hlow c List.mem_cons_self) (Ne.symm hc)
      rw [signedSum, if_neg hc, if_pos hlt, zero_add]
      exact ih hnd' hlow' (by simpa [hc] using h)

end RainbowExample

end

section

open RainbowExample
open PerryRainbow

theorem solution (j : ℕ) (hj : 1 ≤ j) (v : TowerVertex j) (p : (tower j).Walk v v)
    (cs : List (TowerColour j)) (hcs : IsWalkColours p cs) (hp : 1 ≤ p.length) :
    ¬ cs.Nodup := by
  intro hnd
  have hlen := (walk_coord (⟨0, hj⟩ : Fin j) p cs hcs).1
  have hne : cs ≠ [] := by
    rintro rfl
    simp only [List.length_nil] at hlen
    omega
  obtain ⟨c, hc', hmin'⟩ := Finset.exists_min_image cs.toFinset (fun c => c.1.1)
    (List.toFinset_nonempty_iff cs |>.mpr hne)
  have hc : c ∈ cs := List.mem_toFinset.mp hc'
  have hmin : ∀ d ∈ cs, c.1.1 ≤ d.1.1 := fun d hd => hmin' d (List.mem_toFinset.mpr hd)
  have hall := lem_levels j v p cs hcs hp hnd
  have hhigh : Even (higherCount c.1.1 cs) := by
    rw [higherCount_eq_sum]
    exact Finset.even_sum _ fun k _ => (hall k).1
  have hpos : 0 < levelCount c.1.1 cs := List.countP_pos_iff.mpr ⟨c, hc, by simp⟩
  obtain ⟨he, h2⟩ := hall c.1.1
  rw [Nat.even_iff] at he
  refine signedSum_low_two c.1.1 cs hnd hmin (by omega) ?_
  obtain ⟨-, -, hco⟩ := walk_coord c.1.1 p cs hcs
  have hss : sideSign v * sideSign v = 1 := by
    rcases v with x | x <;> simp [sideSign]
  rw [hhigh.neg_one_pow] at hco
  linear_combination -sideSign v * hco - signedSum c.1.1 cs * hss

end
