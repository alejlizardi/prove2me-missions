import KMeansLine.Proofs.CutMoves

namespace KMeansLine

/-- The case `k = 2`: for `n ≥ 2`, all points `x_1 < ... < x_n` and every run of Lloyd's method
with two clusters, the number `T` of steps is at most `1 + 2N`, where `N = n - 2`. This is the
source's `L(n,2) ≤ 1 + 2N`. Since `2 ≤ n`, the natural subtraction does not truncate. -/
theorem thm_k2 {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (hx : StrictMono x)
    (T : ℕ) (b : ℕ → State n 2) (hrun : IsRun x T b) :
    T ≤ 1 + 2 * (n - 2) := by
  rcases T with _ | S
  · exact Nat.zero_le _
  obtain ⟨hS, hne⟩ := cutMoves_init hrun
  have hcover : Finset.range S ⊆ (Finset.range (n - 2)).biUnion fun j =>
      cutMoves_down S b 1 (j + 2) ∪ cutMoves_up S b 1 (j + 1) := by
    intro t ht
    have ht' := Finset.mem_range.1 ht
    obtain ⟨i, hi, hik, hdiff⟩ := cutMoves_exists_ne (hS t ht').2
    obtain rfl : i = 1 := by omega
    have h1 := cutMoves_le_cutAt (hne t ht'.le) 1 (by omega)
    have h2 := cutMoves_cutAt_add_le (hne t ht'.le) 1 1 rfl
    have h3 := cutMoves_le_cutAt (hne (t + 1) ht') 1 (by omega)
    have h4 := cutMoves_cutAt_add_le (hne (t + 1) ht') 1 1 rfl
    simp only [Finset.mem_biUnion, Finset.mem_union, cutMoves_down, cutMoves_up,
      Finset.mem_filter]
    rcases Nat.lt_or_gt_of_ne hdiff with h | h
    · exact ⟨(b t).cutAt 1 - 2, Finset.mem_range.2 (by omega),
        Or.inl ⟨ht, by omega, by omega⟩⟩
    · exact ⟨(b t).cutAt 1 - 1, Finset.mem_range.2 (by omega),
        Or.inr ⟨ht, by omega, by omega⟩⟩
  have hcard : S ≤ ∑ _j ∈ Finset.range (n - 2), 2 := by
    calc S = (Finset.range S).card := (Finset.card_range S).symm
      _ ≤ _ := Finset.card_le_card hcover
      _ ≤ _ := Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    refine le_trans (Finset.card_union_le _ _) ?_
    have hd : (cutMoves_down S b 1 (j + 2)).card ≤ 2 / 2 * ({0} : Finset ℕ).card :=
      cutMoves_card_left le_rfl hn hx hS one_pos one_lt_two (by omega) (by omega) .down (j + 2) _ _
        (fun t ht => cutMoves_mem_down ht)
        (fun t _ => Finset.mem_singleton.2 (cutMoves_cutAt_zero (b t)))
    have hu : (cutMoves_up S b 1 (j + 1)).card ≤ 2 / 2 * ({0} : Finset ℕ).card :=
      cutMoves_card_left le_rfl hn hx hS one_pos one_lt_two (by omega) (by omega) .up (j + 1) _ _
        (fun t ht => cutMoves_mem_up ht)
        (fun t _ => Finset.mem_singleton.2 (cutMoves_cutAt_zero (b t)))
    simp only [Finset.card_singleton] at hd hu
    omega
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hcard
  omega

end KMeansLine
