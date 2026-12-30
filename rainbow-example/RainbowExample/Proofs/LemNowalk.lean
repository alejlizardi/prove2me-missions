import RainbowExample.Defs.TowerWalk
import RainbowExample.Support.WalkSum
import RainbowExample.Proofs.LemLevels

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

theorem lem_nowalk (j : ℕ) (hj : 1 ≤ j) (v : TowerVertex j) (p : (tower j).Walk v v)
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

end RainbowExample
