import Definitions.Def_KMeansLine_V
import Theorems.Thm_KMeansLine_lem_step
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Theorems.Thm_KMeansLine_lem_W
import Theorems.Thm_KMeansLine_lem_S
import Definitions.Def_KMeansLine_Crossing

-- from KMeansLine/Proofs/Lem2Core.lean
namespace KMeansLine

variable {n k : ℕ}

theorem lem_2_cutAt_zero (b : State n k) : b.cutAt 0 = 0 := by
  have h := b.cut_zero
  unfold State.cutAt
  rw [dif_pos (Nat.succ_pos k)]
  exact h

theorem lem_2_cutAt_last (b : State n k) : b.cutAt k = n := by
  have h := b.cut_last
  unfold State.cutAt
  rw [dif_pos (Nat.lt_succ_self k)]
  exact h

theorem lem_2_cutAt_le (b : State n k) (j : ℕ) : b.cutAt j ≤ n := by
  unfold State.cutAt
  split_ifs with h
  · exact (b.mono (Fin.le_last _)).trans b.cut_last.le
  · exact le_rfl

/-- `changes A B` depends only on the values of the word on `[A, B]`. -/
theorem lem_2_changes_congr (A B : ℕ) (s t : ℕ → Bool)
    (h : ∀ j ∈ Set.Icc A B, s j = t j) : changes A B s = changes A B t := by
  unfold changes
  congr 1
  apply Finset.filter_congr
  intro j hj
  rw [Finset.mem_Ico] at hj
  rw [h j ⟨hj.1, hj.2.le⟩, h (j + 1) ⟨by omega, hj.2⟩]

/-- The hypotheses of `lem_S` for a barrier and a step. -/
theorem lem_2_core (hk : 2 ≤ k) (hkn : k ≤ n) (x : Fin n → ℝ) (hx : StrictMono x)
    {i p : ℕ} {z : ℝ} (β : Barrier x k i p z) (b b' : State n k) (hstep : IsStep x b b') :
    β.sign b' β.A = β.sign b β.A ∧ β.sign b' β.B = β.sign b β.B ∧
    (∀ j, β.A < j → j ≤ β.B → β.sign b (j - 1) = true → β.sign b j = true → 0 < β.d b j) ∧
    (∀ j, β.A < j → j ≤ β.B → β.sign b (j - 1) = false → β.sign b j = false → β.d b j < 0) ∧
    (∀ j, β.A < j → j < β.B → (β.sign b' j = true ↔ 0 ≤ β.d b j + β.d b (j + 1))) := by
  have hBk := β.B_le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Barrier.sign
    rcases β.left_end with h | ⟨h, -⟩
    · simp [h]
    · rw [h, lem_2_cutAt_zero, lem_2_cutAt_zero]
  · unfold Barrier.sign
    rcases β.right_end with h | ⟨h, -⟩
    · have h1 := lem_2_cutAt_le b β.B
      have h2 := lem_2_cutAt_le b' β.B
      rw [h, decide_eq_false (by omega), decide_eq_false (by omega)]
    · rw [h, lem_2_cutAt_last, lem_2_cutAt_last]
  · intro j hA hB h1 h2
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have h := β.lt_mean m (by omega) (by omega) (b.cutAt m) (b.cutAt (m + 1))
      (hstep.nonempty m (by omega)) (lem_2_cutAt_le b _) (of_decide_eq_true h1)
      (of_decide_eq_true h2)
    exact sub_pos.mpr h
  · intro j hA hB h1 h2
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have h := β.mean_lt m (by omega) (by omega) (b.cutAt m) (b.cutAt (m + 1))
      (hstep.nonempty m (by omega)) (lem_2_cutAt_le b _)
      (not_le.mp (of_decide_eq_false h1)) (not_le.mp (of_decide_eq_false h2))
    exact sub_neg.mpr h
  · intro j hA hB
    obtain ⟨hq1, hqn⟩ := β.q_mem j hA hB
    have hr : (⟨β.q j - 1, by omega⟩ : Fin n).val + 1 = β.q j := Nat.sub_add_cancel hq1
    have hmu := β.mu_add j hA hB _ hr
    have h := ((lem_step hk hkn x hx b hstep.nonempty).2.1 b' hstep).2.2.2 j (by omega)
      (by omega) ⟨β.q j - 1, by omega⟩
    rw [hr] at h
    unfold Barrier.sign Barrier.d
    rw [decide_eq_true_iff, h]
    constructor <;> intro h' <;> linarith

end KMeansLine

-- from KMeansLine/Proofs/Lem3.lean
namespace KMeansLine

end KMeansLine

open KMeansLine in
theorem solution {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (x : Fin n → ℝ) (hx : StrictMono x)
    (i p : ℕ) (hi : 0 < i) (hik : i < k) (hp : 1 ≤ p) (hpn : p ≤ n)
    (z : ℝ) (hz : ∀ r : Fin n, r.val + 1 = p → x r < z) (β : Barrier x k i p z)
    (b b' : State n k) (hstep : IsStep x b b')
    (hcross : IsDownCrossing b b' i p ∨ IsUpCrossing b b' i p)
    (hd : β.d b (i + 1) = 0 ∨ β.d b i = 0) :
    V β b' + 2 ≤ V β b := by
  obtain ⟨hA, hB, hpos, hneg, hs⟩ := lem_2_core hk hkn x hx β b b' hstep
  have hAB : β.A ≤ β.B := (β.A_lt.trans β.lt_B).le
  have hne : β.sign b' i ≠ β.sign b i := by
    unfold Barrier.sign
    rw [β.q_i]
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [decide_eq_false (not_le.mpr h2), decide_eq_true h1]
      decide
    · rw [decide_eq_true h2, decide_eq_false (not_le.mpr h1)]
      decide
  obtain ⟨h1, h2, phi, hmaps, hmono, -, hphi, himg⟩ :=
    (lem_S β.A β.B hAB (β.sign b) (β.sign b') (β.d b) hA hB hpos hneg hs).2 i β.A_lt β.lt_B
      hne hd.symm
  unfold V
  rw [lem_2_changes_congr β.A β.B (β.sign b') (β.sign b ∘ phi) hphi]
  exact (lem_W β.A β.B hAB (β.sign b) phi hmaps hmono).2 i β.A_lt β.lt_B himg h1 h2
