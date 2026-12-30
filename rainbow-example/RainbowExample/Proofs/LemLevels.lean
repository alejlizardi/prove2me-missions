import RainbowExample.Defs.TowerWalk
import RainbowExample.Support.WalkSum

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
