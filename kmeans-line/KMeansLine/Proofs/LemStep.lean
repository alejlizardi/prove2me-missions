import KMeansLine.Defs.Step
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

namespace KMeansLine

theorem lem_step_mean_card {n a c : ℕ} (hc : c ≤ n) :
    (Finset.univ.filter (fun p : Fin n => a ≤ p.val ∧ p.val < c)).card = c - a := by
  rw [← Nat.card_Ico, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext r
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro h
    exact ⟨⟨r, by omega⟩, h, rfl⟩

theorem lem_step_mean_le {n : ℕ} {x : Fin n → ℝ} {a c : ℕ} {M : ℝ} (hac : a < c) (hc : c ≤ n)
    (h : ∀ p : Fin n, a ≤ p.val → p.val < c → x p ≤ M) : mean x a c ≤ M := by
  have h0 : (a : ℝ) < c := by exact_mod_cast hac
  have h1 := Finset.sum_le_card_nsmul
    (Finset.univ.filter (fun p : Fin n => a ≤ p.val ∧ p.val < c)) x M (by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact h p hp.1 hp.2)
  rw [lem_step_mean_card hc, nsmul_eq_mul, Nat.cast_sub hac.le] at h1
  unfold mean
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem lem_step_mean_ge {n : ℕ} {x : Fin n → ℝ} {a c : ℕ} {M : ℝ} (hac : a < c) (hc : c ≤ n)
    (h : ∀ p : Fin n, a ≤ p.val → p.val < c → M ≤ x p) : M ≤ mean x a c := by
  have h0 : (a : ℝ) < c := by exact_mod_cast hac
  have h1 := Finset.card_nsmul_le_sum
    (Finset.univ.filter (fun p : Fin n => a ≤ p.val ∧ p.val < c)) x M (by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact h p hp.1 hp.2)
  rw [lem_step_mean_card hc, nsmul_eq_mul, Nat.cast_sub hac.le] at h1
  unfold mean
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem lem_step_cutAt_zero {n k : ℕ} (b : State n k) : b.cutAt 0 = 0 := by
  unfold State.cutAt
  rw [dif_pos (Nat.succ_pos k)]
  exact b.cut_zero

theorem lem_step_cutAt_last {n k : ℕ} (b : State n k) : b.cutAt k = n := by
  unfold State.cutAt
  rw [dif_pos (Nat.lt_succ_self k)]
  exact b.cut_last

theorem lem_step_cutAt_mono {n k : ℕ} (b : State n k) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) :
    b.cutAt i ≤ b.cutAt j := by
  unfold State.cutAt
  rw [dif_pos (by omega), dif_pos (by omega)]
  exact b.mono (Fin.mk_le_mk.2 hij)

theorem lem_step_cutAt_le {n k : ℕ} (b : State n k) {j : ℕ} (hj : j ≤ k) : b.cutAt j ≤ n :=
  (lem_step_cutAt_mono b hj le_rfl).trans (lem_step_cutAt_last b).le

theorem lem_step_centre_lt {n k : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (b : State n k) (hb : b.AllNonempty) (j : ℕ) (h0 : 0 < j) (hj : j < k) :
    b.centre x j < b.centre x (j + 1) := by
  have h1 := hb (j - 1) (by omega)
  rw [Nat.sub_add_cancel h0] at h1
  have h2 := hb j hj
  have h3 := lem_step_cutAt_le b (show j + 1 ≤ k from hj)
  unfold State.centre
  rw [Nat.add_sub_cancel]
  calc mean x (b.cutAt (j - 1)) (b.cutAt j) ≤ x ⟨b.cutAt j - 1, by omega⟩ :=
        lem_step_mean_le h1 (by omega) fun p _ h =>
          hx.monotone (Fin.le_def.2 (by simp only; omega))
    _ < x ⟨b.cutAt j, by omega⟩ := hx (Fin.lt_def.2 (by simp only; omega))
    _ ≤ mean x (b.cutAt j) (b.cutAt (j + 1)) :=
        lem_step_mean_ge h2 h3 fun p h _ => hx.monotone (Fin.le_def.2 (by simpa using h))

theorem lem_step_strict {k : ℕ} {M : ℕ → ℝ} (hM : ∀ j, 0 < j → j < k → M j < M (j + 1))
    {j l : ℕ} (h0 : 0 < j) (hjl : j < l) (hl : l ≤ k) : M j < M l := by
  induction l, hjl using Nat.le_induction with
  | base => exact hM j h0 (by omega)
  | succ l h ih => exact (ih (by omega)).trans (hM l (by omega) (by omega))

theorem lem_step_le {k : ℕ} {M : ℕ → ℝ} (hM : ∀ j, 0 < j → j < k → M j < M (j + 1))
    {j l : ℕ} (h0 : 0 < j) (hjl : j ≤ l) (hl : l ≤ k) : M j ≤ M l := by
  rcases hjl.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (lem_step_strict hM h0 h hl).le

theorem lem_step_abs {y a c : ℝ} (h : a < c) : |y - a| ≤ |y - c| ↔ 2 * y ≤ a + c := by
  rw [← sq_le_sq]
  constructor
  · intro h1
    by_contra h2
    nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 (not_le.1 h2))]
  · intro h1
    nlinarith [mul_nonneg (sub_pos.2 h).le (sub_nonneg.2 h1)]

/-- The leftmost nearest index, read off from the midpoints. -/
theorem lem_step_leftmost {n k : ℕ} {x : Fin n → ℝ} {b : State n k}
    (hM : ∀ j, 0 < j → j < k → b.centre x j < b.centre x (j + 1)) (y : ℝ) {j : ℕ}
    (h1 : 1 ≤ j) (hj : j ≤ k) :
    IsLeftmostNearest x b y j ↔
      (∀ i, 0 < i → i < j → b.centre x i + b.centre x (i + 1) < 2 * y) ∧
      (∀ i, j ≤ i → i < k → 2 * y ≤ b.centre x i + b.centre x (i + 1)) := by
  constructor
  · rintro ⟨hn, hl⟩
    constructor
    · intro i h0 hij
      by_contra h
      have h2 := lem_step_le hM (Nat.succ_pos i) (show i + 1 ≤ j from hij) hj
      have h3 := (lem_step_abs (y := y) (lem_step_strict hM h0 hij hj)).2 (by linarith)
      have := hl i h0 (by omega) fun l a c => h3.trans (hn l a c)
      omega
    · intro i hji hik
      have h2 := lem_step_le hM h1 hji hik.le
      have h3 := (lem_step_abs (y := y)
        (lem_step_strict hM h1 (show j < i + 1 by omega) hik)).1 (hn (i + 1) (by omega) hik)
      linarith
  · rintro ⟨hL, hR⟩
    have hlt : ∀ l, 1 ≤ l → l < j → |y - b.centre x j| < |y - b.centre x l| := by
      intro l h0 hlj
      rw [← not_le, lem_step_abs (lem_step_strict hM h0 hlj hj), not_le]
      have h2 := hL (j - 1) (by omega) (by omega)
      rw [Nat.sub_add_cancel h1] at h2
      have h3 := lem_step_le hM h0 (show l ≤ j - 1 by omega) (by omega)
      linarith
    constructor
    · intro l h0 hlk
      rcases lt_trichotomy l j with h | rfl | h
      · exact (hlt l h0 h).le
      · exact le_rfl
      · rw [lem_step_abs (lem_step_strict hM h1 h hlk)]
        have h2 := hR j le_rfl (by omega)
        have h3 := lem_step_le hM (Nat.succ_pos j) (show j + 1 ≤ l from h) hlk
        linarith
    · intro l h0 hlk hln
      by_contra h
      exact absurd (hln j h1 hj) (not_le.2 (hlt l h0 (by omega)))

theorem lem_step_count {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) (c : ℝ) (r : Fin n) :
    r.val + 1 ≤ (Finset.univ.filter (fun p : Fin n => 2 * x p ≤ c)).card ↔ 2 * x r ≤ c := by
  constructor
  · intro h
    by_contra h1
    have h2 : (Finset.univ.filter (fun p : Fin n => 2 * x p ≤ c)) ⊆ Finset.Iio r := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_Iio]
      by_contra h3
      have := hx.monotone (not_lt.1 h3)
      linarith [hp.2]
    have h3 := Finset.card_le_card h2
    rw [Fin.card_Iio] at h3
    omega
  · intro h
    have h2 : Finset.Iic r ⊆ (Finset.univ.filter (fun p : Fin n => 2 * x p ≤ c)) := by
      intro p hp
      have := hx.monotone (Finset.mem_Iic.1 hp)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith⟩
    have h3 := Finset.card_le_card h2
    rwa [Fin.card_Iic] at h3

theorem lem_step_mem {n k : ℕ} (b : State n k) (p : Fin n) (j : ℕ) :
    p ∈ b.cluster j ↔ b.cutAt (j - 1) < p.val + 1 ∧ p.val + 1 ≤ b.cutAt j := by
  simp [State.cluster]

theorem lem_step_exists_cluster {n k : ℕ} (b : State n k) (p : Fin n) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ p ∈ b.cluster j := by
  classical
  have hex : ∃ j, p.val + 1 ≤ b.cutAt j := ⟨k, by rw [lem_step_cutAt_last]; exact p.isLt⟩
  have h1 := Nat.find_spec hex
  have h0 : 1 ≤ Nat.find hex := by
    by_contra h
    rw [show Nat.find hex = 0 by omega, lem_step_cutAt_zero] at h1
    omega
  refine ⟨Nat.find hex, h0, Nat.find_min' hex (by rw [lem_step_cutAt_last]; exact p.isLt), ?_⟩
  rw [lem_step_mem]
  exact ⟨not_le.1 (Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)), h1⟩

theorem lem_step_cut_iff {n k : ℕ} {x : Fin n → ℝ} {b b' : State n k}
    (hM : ∀ j, 0 < j → j < k → b.centre x j < b.centre x (j + 1)) (h : IsStep x b b')
    (i : ℕ) (h0 : 0 < i) (hi : i < k) (r : Fin n) :
    r.val + 1 ≤ b'.cutAt i ↔ 2 * x r ≤ b.centre x i + b.centre x (i + 1) := by
  obtain ⟨j, h1, hj, hr⟩ := lem_step_exists_cluster b' r
  obtain ⟨hL, hR⟩ := (lem_step_leftmost hM (x r) h1 hj).1 ((h.assign r j h1 hj).1 hr)
  rw [lem_step_mem] at hr
  constructor
  · intro h2
    refine hR i ?_ hi
    by_contra h3
    have := lem_step_cutAt_mono b' (show i ≤ j - 1 by omega) (by omega)
    omega
  · intro h2
    have h3 : j ≤ i := by
      by_contra h3
      linarith [hL i h0 (by omega)]
    exact hr.2.trans (lem_step_cutAt_mono b' h3 hi.le)

theorem lem_step_isStep {n k : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) {b b' : State n k}
    (hb : b.AllNonempty)
    (h : ∀ j, 0 < j → j < k →
        b'.cutAt j =
          (Finset.univ.filter
            (fun p : Fin n => 2 * x p ≤ b.centre x j + b.centre x (j + 1))).card) :
    IsStep x b b' := by
  have hM := lem_step_centre_lt x hx b hb
  have hc : ∀ i, 0 < i → i < k → ∀ r : Fin n,
      (r.val + 1 ≤ b'.cutAt i ↔ 2 * x r ≤ b.centre x i + b.centre x (i + 1)) := by
    intro i h0 hi r
    rw [h i h0 hi]
    exact lem_step_count hx _ r
  refine ⟨hb, fun p j h1 hj => ?_⟩
  rw [lem_step_leftmost hM (x p) h1 hj, lem_step_mem]
  constructor
  · rintro ⟨hl, hr⟩
    constructor
    · intro i h0 hij
      rw [← not_le, ← hc i h0 (by omega) p]
      have := lem_step_cutAt_mono b' (show i ≤ j - 1 by omega) (by omega)
      omega
    · intro i hji hi
      exact (hc i (by omega) hi p).1 (hr.trans (lem_step_cutAt_mono b' hji hi.le))
  · rintro ⟨hL, hR⟩
    constructor
    · rcases Nat.eq_zero_or_pos (j - 1) with h0 | h0
      · rw [h0, lem_step_cutAt_zero]
        omega
      · rw [← not_le, hc (j - 1) h0 (by omega) p, not_le]
        exact hL (j - 1) h0 (by omega)
    · rcases hj.eq_or_lt with rfl | h2
      · rw [lem_step_cutAt_last]
        exact p.isLt
      · exact (hc j h1 h2 p).2 (hR j le_rfl h2)

theorem lem_step_exists {n k : ℕ} (hk : 2 ≤ k) {x : Fin n → ℝ} {b : State n k}
    (hM : ∀ j, 0 < j → j < k → b.centre x j < b.centre x (j + 1)) :
    ∃ b' : State n k, ∀ j, 0 < j → j < k →
        b'.cutAt j =
          (Finset.univ.filter
            (fun p : Fin n => 2 * x p ≤ b.centre x j + b.centre x (j + 1))).card := by
  let f : ℕ → ℕ := fun j => if j = 0 then 0 else if j = k then n else
    (Finset.univ.filter (fun p : Fin n => 2 * x p ≤ b.centre x j + b.centre x (j + 1))).card
  have hf : ∀ i j, i ≤ j → j ≤ k → f i ≤ f j := by
    intro i j hij hj
    by_cases hi0 : i = 0
    · simp [f, hi0]
    by_cases hjk : j = k
    · have : f j = n := by simp only [f]; rw [if_neg (by omega), if_pos hjk]
      rw [this]
      simp only [f]
      rw [if_neg hi0]
      split_ifs
      · exact le_rfl
      · exact (Finset.card_le_univ _).trans (Fintype.card_fin n).le
    · simp only [f]
      rw [if_neg hi0, if_neg (by omega), if_neg (by omega), if_neg hjk]
      apply Finset.card_le_card
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      have h1 := lem_step_le hM (by omega) hij hj
      have h2 := lem_step_le hM (Nat.succ_pos i) (show i + 1 ≤ j + 1 by omega) (by omega)
      exact ⟨hp.1, by linarith [hp.2]⟩
  refine ⟨⟨fun j => f j.val, by simp [f], ?_, fun i j hij => hf _ _ hij (by omega)⟩, ?_⟩
  · simp only [f, Fin.val_last]
    rw [if_neg (by omega), if_pos trivial]
  · intro j h0 hj
    unfold State.cutAt
    rw [dif_pos (by omega)]
    simp only [f]
    rw [if_neg (by omega), if_neg (by omega)]

/-- The cut formula for the step. Let `b` be a state with all clusters non-empty. Then
`M_j < M_{j+1}` for `0 < j < k`. If `b'` is the step of `b`, then `b'_0 = 0`, `b'_k = n`, and for
`0 < j < k`: `b'_j = #{p : 2 x_p ≤ M_j + M_{j+1}}`, hence (*) `b'_j ≥ q` iff
`M_j + M_{j+1} ≥ 2 x_q`, for `1 ≤ q ≤ n`. Conversely, the cut formula is the nearest-mean rule:
a state `b'` whose cuts satisfy it for all `0 < j < k` is the step of `b` (`b'_0 = 0` and
`b'_k = n` hold for every state). The step of `b` exists. The source's `q` is `r.val + 1` for
`r : Fin n`, and its `x_q` is `x r`. -/
theorem lem_step {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (x : Fin n → ℝ) (hx : StrictMono x)
    (b : State n k) (hb : b.AllNonempty) :
    (∀ j, 0 < j → j < k → b.centre x j < b.centre x (j + 1)) ∧
    (∀ b' : State n k, IsStep x b b' →
      b'.cutAt 0 = 0 ∧ b'.cutAt k = n ∧
      (∀ j, 0 < j → j < k →
        b'.cutAt j =
          (Finset.univ.filter
            (fun p : Fin n => 2 * x p ≤ b.centre x j + b.centre x (j + 1))).card) ∧
      (∀ j, 0 < j → j < k → ∀ r : Fin n,
        r.val + 1 ≤ b'.cutAt j ↔ 2 * x r ≤ b.centre x j + b.centre x (j + 1))) ∧
    (∀ b' : State n k,
      (∀ j, 0 < j → j < k →
        b'.cutAt j =
          (Finset.univ.filter
            (fun p : Fin n => 2 * x p ≤ b.centre x j + b.centre x (j + 1))).card) →
      IsStep x b b') ∧
    ∃ b' : State n k, IsStep x b b' := by
  have hM := lem_step_centre_lt x hx b hb
  refine ⟨hM, ?_, fun b' h => lem_step_isStep hx hb h, ?_⟩
  · intro b' h
    have hc := lem_step_cut_iff hM h
    refine ⟨lem_step_cutAt_zero b', lem_step_cutAt_last b', ?_, hc⟩
    intro j h0 hj
    have h1 := lem_step_mean_card (a := 0) (lem_step_cutAt_le b' hj.le)
    rw [Nat.sub_zero] at h1
    rw [← h1]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hc j h0 hj p]
    omega
  · obtain ⟨b', h⟩ := lem_step_exists hk hM
    exact ⟨b', lem_step_isStep hx hb h⟩

end KMeansLine
