import Definitions.Def_Cycbp_PathRound

open Cycbp
open SimpleGraph

/-- Dealing `α` copies of one generator and `β` of another into `T` groups of at most `B`. -/
theorem solution (B : ℕ) : ∀ T α β : ℕ, α + β ≤ T * B →
    ∃ a c : ℕ → ℕ, (∀ j, j < T → a j + c j ≤ B) ∧
      ∑ j ∈ Finset.range T, a j = α ∧ ∑ j ∈ Finset.range T, c j = β := by
  intro T
  induction T with
  | zero =>
    intro α β h
    refine ⟨fun _ => 0, fun _ => 0, fun j hj => absurd hj (Nat.not_lt_zero _), ?_, ?_⟩ <;>
      simp <;> omega
  | succ T ih =>
    intro α β h
    obtain ⟨a0, ha0⟩ : ∃ a0, a0 = min α B := ⟨_, rfl⟩
    obtain ⟨c0, hc0⟩ : ∃ c0, c0 = min β (B - a0) := ⟨_, rfl⟩
    have hle : (α - a0) + (β - c0) ≤ T * B := by
      rw [Nat.succ_mul] at h
      rcases Nat.lt_or_ge (a0 + c0) B with hlt | hge
      · have : a0 = α ∧ c0 = β := by omega
        omega
      · omega
    obtain ⟨a, c, hac, hsa, hsc⟩ := ih (α - a0) (β - c0) hle
    refine ⟨fun j => if j < T then a j else a0, fun j => if j < T then c j else c0, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hjT : j < T
      · simp only [hjT, ite_true]; exact hac j hjT
      · simp only [hjT, ite_false]; omega
    · rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := a) (fun j hj => by
        simp [Finset.mem_range.mp hj]), hsa]
      simp only [lt_irrefl, ite_false]
      omega
    · rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := c) (fun j hj => by
        simp [Finset.mem_range.mp hj]), hsc]
      simp only [lt_irrefl, ite_false]
      omega
