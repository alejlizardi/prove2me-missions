import KMeansLine.Proofs.CutMoves

namespace KMeansLine

/-- The bound for the moves from one position of one cut, in one direction. -/
lemma cutMoves_card_le {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) {x : Fin n → ℝ} (hx : StrictMono x)
    {S : ℕ} {b : ℕ → State n k} (hrun : IsRun x S b) (hne : ∀ t, t ≤ S → (b t).AllNonempty)
    {i p : ℕ} (hi : 0 < i) (hik : i < k) (hp : 1 ≤ p) (hpn : p ≤ n) (d : Direction) (j : ℕ)
    (M : Finset ℕ)
    (hM : ∀ t ∈ M, t < S ∧ IsCrossing d (b t) (b (t + 1)) i p ∧ (b t).cutAt i = i + j) :
    M.card ≤ k / 2 * min (n - k + 1 - j) (j + 1) := by
  rw [← Nat.mul_min_mul_left]
  refine le_min ?_ ?_
  · have h := cutMoves_card_right hk hkn hx hrun hi hik hp hpn d (i + j) M
      (Finset.Ioc (i + j) (i + 1 + (n - k))) hM (by
        intro t ht
        obtain ⟨h1, -, h3⟩ := hM t ht
        have h4 := hne t h1.le i hik
        have h5 := cutMoves_cutAt_add_le (hne t h1.le) (k - (i + 1)) (i + 1) (by omega)
        rw [Finset.mem_Ioc]
        omega)
    rw [Nat.card_Ioc] at h
    refine h.trans_eq (congrArg (k / 2 * ·) ?_)
    omega
  · have h := cutMoves_card_left hk hkn hx hrun hi hik hp hpn d (i + j) M
      (Finset.Ico (i - 1) (i + j)) hM (by
        intro t ht
        obtain ⟨h1, -, h3⟩ := hM t ht
        have h4 := hne t h1.le (i - 1) (by omega)
        have h5 := cutMoves_le_cutAt (hne t h1.le) (i - 1) (by omega)
        rw [Nat.sub_add_cancel hi] at h4
        rw [Finset.mem_Ico]
        omega)
    rw [Nat.card_Ico] at h
    refine h.trans_eq (congrArg (k / 2 * ·) ?_)
    omega

/-- Main theorem. For `n ≥ k ≥ 2`, all points `x_1 < ... < x_n` and every run of Lloyd's method
with `k` clusters, the number `T` of steps is at most
`1 + 2 (k-1) floor(k/2) floor((N+2)^2/4)`, where `N = n - k`. This is the source's bound on
`L(n,k)`, the largest possible `T`. Since `2 ≤ k ≤ n`, the natural subtractions do not truncate;
the floors are natural-number divisions. -/
theorem thm_main {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (x : Fin n → ℝ) (hx : StrictMono x)
    (T : ℕ) (b : ℕ → State n k) (hrun : IsRun x T b) :
    T ≤ 1 + 2 * (k - 1) * (k / 2) * ((n - k + 2) ^ 2 / 4) := by
  rcases T with _ | S
  · exact Nat.zero_le _
  obtain ⟨hS, hne⟩ := cutMoves_init hrun
  have hcover : Finset.range S ⊆ (Finset.Ico 1 k).biUnion fun i =>
      (Finset.range (n - k + 1)).biUnion fun j =>
        cutMoves_down S b i (i + j) ∪ cutMoves_up S b i (i + j) := by
    intro t ht
    have ht' := Finset.mem_range.1 ht
    obtain ⟨i, hi, hik, hdiff⟩ := cutMoves_exists_ne (hS t ht').2
    have h1 := cutMoves_le_cutAt (hne t ht'.le) i hik.le
    have h2 := cutMoves_cutAt_add_le (hne t ht'.le) (k - i) i (by omega)
    simp only [Finset.mem_biUnion, Finset.mem_union, cutMoves_down, cutMoves_up,
      Finset.mem_filter, Finset.mem_Ico]
    refine ⟨i, ⟨hi, hik⟩, (b t).cutAt i - i, Finset.mem_range.2 (by omega), ?_⟩
    rcases Nat.lt_or_gt_of_ne hdiff with h | h
    · exact Or.inl ⟨ht, by omega, by omega⟩
    · exact Or.inr ⟨ht, by omega, by omega⟩
  have hcard : S ≤ ∑ i ∈ Finset.Ico 1 k, ∑ j ∈ Finset.range (n - k + 1),
      2 * (k / 2) * min (n - k + 1 - j) (j + 1) := by
    calc S = (Finset.range S).card := (Finset.card_range S).symm
      _ ≤ _ := Finset.card_le_card hcover
      _ ≤ _ := Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum fun i hi => ?_
    refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun j hj => ?_)
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_range] at hj
    refine le_trans (Finset.card_union_le _ _) ?_
    have hd : (cutMoves_down S b i (i + j)).card ≤ k / 2 * min (n - k + 1 - j) (j + 1) :=
      cutMoves_card_le hk hkn hx hS hne hi.1 hi.2 (by omega) (by omega) .down j _
        fun t ht => cutMoves_mem_down ht
    have hu : (cutMoves_up S b i (i + j)).card ≤ k / 2 * min (n - k + 1 - j) (j + 1) :=
      cutMoves_card_le hk hkn hx hS hne hi.1 hi.2 (by omega) (by omega) .up j _
        fun t ht => cutMoves_mem_up ht
    rw [mul_assoc]
    omega
  simp only [← Finset.mul_sum, cutMoves_sum_min, Finset.sum_const, Nat.card_Ico,
    smul_eq_mul] at hcard
  calc S + 1 ≤ (k - 1) * (2 * (k / 2) * ((n - k + 2) ^ 2 / 4)) + 1 :=
        Nat.succ_le_succ (hcard.trans_eq (by ring))
    _ = _ := by ring

end KMeansLine
