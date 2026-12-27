import Mathlib.Tactic
import Theorems.Thm_KMeansLine_thm_count

-- from KMeansLine/Proofs/CutMoves.lean
namespace KMeansLine

variable {n k : ℕ}

lemma cutMoves_cutAt_zero (b : State n k) : b.cutAt 0 = 0 := by
  have h : (0 : ℕ) < k + 1 := by omega
  simp only [State.cutAt, h, dite_true]
  exact b.cut_zero

lemma cutMoves_cutAt_last (b : State n k) : b.cutAt k = n := by
  have h : k < k + 1 := by omega
  simp only [State.cutAt, h, dite_true]
  exact b.cut_last

lemma cutMoves_le_cutAt {b : State n k} (hb : b.AllNonempty) :
    ∀ i, i ≤ k → i ≤ b.cutAt i
  | 0, _ => Nat.zero_le _
  | i + 1, h => by
    have h1 := cutMoves_le_cutAt hb i (by omega)
    have h2 := hb i (by omega)
    omega

lemma cutMoves_cutAt_add_le {b : State n k} (hb : b.AllNonempty) (m : ℕ) :
    ∀ i, i + m = k → b.cutAt i + m ≤ n := by
  induction m with
  | zero =>
    intro i h
    have : i = k := by omega
    subst this
    exact (cutMoves_cutAt_last b).le
  | succ m ih =>
    intro i h
    have h1 := ih (i + 1) (by omega)
    have h2 := hb i (by omega)
    omega

/-- Two different states differ in an inner cut. -/
lemma cutMoves_exists_ne {b b' : State n k} (h : b' ≠ b) :
    ∃ i, 0 < i ∧ i < k ∧ b'.cutAt i ≠ b.cutAt i := by
  by_contra hcon
  push Not at hcon
  apply h
  ext ⟨i, hi⟩
  have key : b'.cutAt i = b.cutAt i := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; rw [cutMoves_cutAt_zero, cutMoves_cutAt_zero]
    · rcases Nat.lt_or_ge i k with h1 | h1
      · exact hcon i h0 h1
      · have : i = k := by omega
        subst this
        rw [cutMoves_cutAt_last, cutMoves_cutAt_last]
  simpa only [State.cutAt, hi, dite_true] using key

/-- Crossings of `p` by `i` from the position `a`, whose next cut lies in `W`. -/
lemma cutMoves_card_right (hk : 2 ≤ k) (hkn : k ≤ n) {x : Fin n → ℝ} (hx : StrictMono x)
    {S : ℕ} {b : ℕ → State n k} (hrun : IsRun x S b) {i p : ℕ} (hi : 0 < i) (hik : i < k)
    (hp : 1 ≤ p) (hpn : p ≤ n) (d : Direction) (a : ℕ) (M W : Finset ℕ)
    (hM : ∀ t ∈ M, t < S ∧ IsCrossing d (b t) (b (t + 1)) i p ∧ (b t).cutAt i = a)
    (hW : ∀ t ∈ M, (b t).cutAt (i + 1) ∈ W) : M.card ≤ k / 2 * W.card := by
  classical
  refine Finset.card_le_mul_card_image_of_maps_to hW _ fun c _ => ?_
  refine le_trans (Finset.card_le_card ?_)
    (thm_count hk hkn x hx S b hrun i p hi hik hp hpn d (mean x a c)).1
  intro t ht
  rw [Finset.mem_filter] at ht
  obtain ⟨h1, h2, h3⟩ := hM t ht.1
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_range.2 h1, h2, ?_⟩
  simp only [rightMean, State.centre, Nat.add_sub_cancel, h3, ht.2]

/-- Crossings of `p` by `i` from the position `a`, whose previous cut lies in `W`. -/
lemma cutMoves_card_left (hk : 2 ≤ k) (hkn : k ≤ n) {x : Fin n → ℝ} (hx : StrictMono x)
    {S : ℕ} {b : ℕ → State n k} (hrun : IsRun x S b) {i p : ℕ} (hi : 0 < i) (hik : i < k)
    (hp : 1 ≤ p) (hpn : p ≤ n) (d : Direction) (a : ℕ) (M W : Finset ℕ)
    (hM : ∀ t ∈ M, t < S ∧ IsCrossing d (b t) (b (t + 1)) i p ∧ (b t).cutAt i = a)
    (hW : ∀ t ∈ M, (b t).cutAt (i - 1) ∈ W) : M.card ≤ k / 2 * W.card := by
  classical
  refine Finset.card_le_mul_card_image_of_maps_to hW _ fun c _ => ?_
  refine le_trans (Finset.card_le_card ?_)
    (thm_count hk hkn x hx S b hrun i p hi hik hp hpn d (mean x c a)).2
  intro t ht
  rw [Finset.mem_filter] at ht
  obtain ⟨h1, h2, h3⟩ := hM t ht.1
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_range.2 h1, h2, ?_⟩
  simp only [leftMean, State.centre, h3, ht.2]

/-- The steps `t < S` that take the cut `i` from `a` downwards. -/
def cutMoves_down (S : ℕ) (b : ℕ → State n k) (i a : ℕ) : Finset ℕ :=
  {t ∈ Finset.range S | (b t).cutAt i = a ∧ (b (t + 1)).cutAt i < a}

/-- The steps `t < S` that take the cut `i` from `a` upwards. -/
def cutMoves_up (S : ℕ) (b : ℕ → State n k) (i a : ℕ) : Finset ℕ :=
  {t ∈ Finset.range S | (b t).cutAt i = a ∧ a < (b (t + 1)).cutAt i}

lemma cutMoves_mem_down {S : ℕ} {b : ℕ → State n k} {i a t : ℕ}
    (h : t ∈ cutMoves_down S b i a) :
    t < S ∧ IsCrossing .down (b t) (b (t + 1)) i a ∧ (b t).cutAt i = a := by
  simp only [cutMoves_down, Finset.mem_filter, Finset.mem_range] at h
  exact ⟨h.1, ⟨h.2.1.ge, h.2.2⟩, h.2.1⟩

lemma cutMoves_mem_up {S : ℕ} {b : ℕ → State n k} {i a t : ℕ}
    (h : t ∈ cutMoves_up S b i a) :
    t < S ∧ IsCrossing .up (b t) (b (t + 1)) i (a + 1) ∧ (b t).cutAt i = a := by
  simp only [cutMoves_up, Finset.mem_filter, Finset.mem_range] at h
  exact ⟨h.1, ⟨by omega, h.2.2⟩, h.2.1⟩

/-- All but the last step of a run form a run through states without empty clusters. -/
lemma cutMoves_init {x : Fin n → ℝ} {S : ℕ} {b : ℕ → State n k} (h : IsRun x (S + 1) b) :
    IsRun x S b ∧ ∀ t, t ≤ S → (b t).AllNonempty :=
  ⟨fun t ht => h t (by omega), fun t ht => (h t (by omega)).1.nonempty⟩

lemma cutMoves_sum_min : ∀ N : ℕ,
    ∑ j ∈ Finset.range (N + 1), min (N + 1 - j) (j + 1) = (N + 2) ^ 2 / 4
  | 0 => by decide
  | 1 => by decide
  | N + 2 => by
    have ih := cutMoves_sum_min N
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have h : ∀ j ∈ Finset.range (N + 1),
        min (N + 2 + 1 - (j + 1)) (j + 1 + 1) = min (N + 1 - j) (j + 1) + 1 := by
      intro j hj
      rw [Finset.mem_range] at hj
      omega
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, ih]
    have e : (N + 2 + 2) ^ 2 = (N + 2) ^ 2 + (N + 3) * 4 := by ring
    rw [e, Nat.add_mul_div_right _ _ (by norm_num)]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega

end KMeansLine

-- from KMeansLine/Proofs/ThmK2.lean
namespace KMeansLine

end KMeansLine

open KMeansLine in
theorem solution {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (hx : StrictMono x)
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
