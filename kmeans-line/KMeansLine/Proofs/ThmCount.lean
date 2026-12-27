import KMeansLine.Defs.Crossing
import KMeansLine.Proofs.Lem1
import KMeansLine.Proofs.Lem2
import KMeansLine.Proofs.Lem3
import KMeansLine.Proofs.LemStep
import Mathlib.Tactic

namespace KMeansLine

/-- A potential that never rises and drops by two on the times in `P`. -/
theorem thm_count_potential (W : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P] (T : ℕ)
    (h1 : ∀ t, t < T → W (t + 1) ≤ W t) (h2 : ∀ t, t < T → P t → W (t + 1) + 2 ≤ W t) :
    2 * ((Finset.range T).filter P).card + W T ≤ W 0 := by
  induction T with
  | zero => simp
  | succ T ih =>
    have ih' := ih (fun t ht => h1 t (by omega)) (fun t ht => h2 t (by omega))
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hP
    · rw [Finset.card_insert_of_notMem (by simp)]
      have := h2 T (by omega) hP
      omega
    · have := h1 T (by omega)
      omega

theorem thm_count_card {n a c : ℕ} (hc : c ≤ n) :
    (Finset.univ.filter (fun p : Fin n => a ≤ p.val ∧ p.val < c)).card = c - a := by
  rw [← Nat.card_Ico, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext m
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply, Finset.mem_Ico]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro hm
    exact ⟨⟨m, by omega⟩, hm, rfl⟩

theorem thm_count_const {n a c : ℕ} (hac : a < c) (hc : c ≤ n) (y : ℝ) :
    (∑ _p : Fin n with a ≤ _p.val ∧ _p.val < c, y) = y * ((c : ℝ) - a) := by
  rw [Finset.sum_const, thm_count_card hc, nsmul_eq_mul, Nat.cast_sub hac.le, mul_comm]

theorem thm_count_nonempty {n a c : ℕ} (hac : a < c) (hc : c ≤ n) :
    (Finset.univ.filter (fun p : Fin n => a ≤ p.val ∧ p.val < c)).Nonempty :=
  ⟨⟨a, by omega⟩, by simp [hac]⟩

theorem thm_count_lt_mean {n a c : ℕ} (x : Fin n → ℝ) (hac : a < c) (hc : c ≤ n) (y : ℝ)
    (h : ∀ p : Fin n, a ≤ p.val → p.val < c → y < x p) : y < mean x a c := by
  have hpos : (0 : ℝ) < (c : ℝ) - a := sub_pos.2 (by exact_mod_cast hac)
  unfold mean
  rw [lt_div_iff₀ hpos, ← thm_count_const hac hc y]
  refine Finset.sum_lt_sum_of_nonempty (thm_count_nonempty hac hc) fun p hp => ?_
  have hp' := (Finset.mem_filter.1 hp).2
  exact h p hp'.1 hp'.2

theorem thm_count_mean_lt {n a c : ℕ} (x : Fin n → ℝ) (hac : a < c) (hc : c ≤ n) (y : ℝ)
    (h : ∀ p : Fin n, a ≤ p.val → p.val < c → x p < y) : mean x a c < y := by
  have hpos : (0 : ℝ) < (c : ℝ) - a := sub_pos.2 (by exact_mod_cast hac)
  unfold mean
  rw [div_lt_iff₀ hpos, ← thm_count_const hac hc y]
  refine Finset.sum_lt_sum_of_nonempty (thm_count_nonempty hac hc) fun p hp => ?_
  have hp' := (Finset.mem_filter.1 hp).2
  exact h p hp'.1 hp'.2

theorem thm_count_cutAt_le {n k : ℕ} (b : State n k) (j : ℕ) : b.cutAt j ≤ n := by
  unfold State.cutAt
  split_ifs with h
  · exact (b.mono (Fin.le_last _)).trans b.cut_last.le
  · exact le_rfl

theorem thm_count_cross {i p n k : ℕ} {d : Direction} {b b' : State n k}
    (h : IsCrossing d b b' i p) : IsDownCrossing b b' i p ∨ IsUpCrossing b b' i p := by
  cases d
  · exact Or.inl h
  · exact Or.inr h

/-- In a crossing step the left mean is below `x_p` and the right mean above it. -/
theorem thm_count_means {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (x : Fin n → ℝ)
    (hx : StrictMono x) (i p : ℕ) (hi : 0 < i) (hik : i < k) (b b' : State n k)
    (hstep : IsStep x b b') (hc : IsDownCrossing b b' i p ∨ IsUpCrossing b b' i p)
    (r : Fin n) (hr : r.val + 1 = p) :
    b.centre x i < x r ∧ x r < b.centre x (i + 1) := by
  obtain ⟨-, h2, -, -⟩ := lem_step hk hkn x hx b hstep.nonempty
  have hcut := (h2 b' hstep).2.2.2 i hi hik r
  rw [hr] at hcut
  rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩
  · have hs : b.centre x i + b.centre x (i + 1) < 2 * x r :=
      not_le.1 fun hle => absurd (hcut.2 hle) (by omega)
    have hR : x r < b.centre x (i + 1) :=
      thm_count_lt_mean x (hstep.nonempty i hik) (thm_count_cutAt_le b _) _
        fun q hq _ => hx (Fin.lt_def.2 (by
          have hq' : b.cutAt i ≤ q.val := hq
          omega))
    exact ⟨by linarith, hR⟩
  · have hs := hcut.1 h'
    have hne := hstep.nonempty (i - 1) (by omega)
    rw [Nat.sub_add_cancel hi] at hne
    have hL : b.centre x i < x r :=
      thm_count_mean_lt x hne (thm_count_cutAt_le b _) _
        fun q _ hq => hx (Fin.lt_def.2 (by omega))
    exact ⟨hL, by linarith⟩

/-- Crossing times at which `d_{i+1} = 0` or `d_i = 0` for one barrier: at most `k / 2`. -/
theorem thm_count_barrier {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (x : Fin n → ℝ)
    (hx : StrictMono x) (T : ℕ) (b : ℕ → State n k) (hrun : IsRun x T b)
    (i p : ℕ) (hi : 0 < i) (hik : i < k) (hp : 1 ≤ p) (hpn : p ≤ n)
    (z : ℝ) (hz : ∀ r : Fin n, r.val + 1 = p → x r < z) (β : Barrier x k i p z)
    (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ t, P t → (IsDownCrossing (b t) (b (t + 1)) i p ∨ IsUpCrossing (b t) (b (t + 1)) i p) ∧
      (β.d (b t) (i + 1) = 0 ∨ β.d (b t) i = 0)) :
    ((Finset.range T).filter P).card ≤ k / 2 := by
  have h := thm_count_potential (fun t => V β (b t)) P T
    (fun t ht => lem_2 hk hkn x hx i p hi hik hp hpn z hz β _ _ (hrun t ht).1)
    (fun t ht hPt => lem_3 hk hkn x hx i p hi hik hp hpn z hz β _ _ (hrun t ht).1
      (hP t hPt).1 (hP t hPt).2)
  have hV : V β (b 0) ≤ β.B - β.A := by
    unfold V changes
    exact (Finset.card_filter_le _ _).trans (Nat.card_Ico _ _).le
  have hB := β.B_le
  omega

/-- Count per value. In a run, for a fixed cut `0 < i < k`, level `1 ≤ p ≤ n` and direction, and
for every real `z`: `D^R(z) ≤ k/2` and `D^L(z) ≤ k/2`. The counts are integers, so the bound is
stated with the floor of `k/2` (natural-number division). -/
theorem thm_count {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (x : Fin n → ℝ) (hx : StrictMono x)
    (T : ℕ) (b : ℕ → State n k) (hrun : IsRun x T b)
    (i p : ℕ) (hi : 0 < i) (hik : i < k) (hp : 1 ≤ p) (hpn : p ≤ n)
    (d : Direction) (z : ℝ) :
    crossCountRight x T b d i p z ≤ k / 2 ∧ crossCountLeft x T b d i p z ≤ k / 2 := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : Fin n, r.val + 1 = p := ⟨⟨p - 1, by omega⟩, Nat.sub_add_cancel hp⟩
  have huniq : ∀ r' : Fin n, r'.val + 1 = p → r' = r := fun r' h => Fin.ext (by omega)
  constructor
  · unfold crossCountRight
    by_cases hz : x r < z
    · have hz' : ∀ r' : Fin n, r'.val + 1 = p → x r' < z := fun r' h => huniq r' h ▸ hz
      obtain ⟨β⟩ := lem_1 hk hkn x hx i p hi hik hp hpn z hz'
      refine thm_count_barrier hk hkn x hx T b hrun i p hi hik hp hpn z hz' β _ ?_
      rintro t ⟨hc, hm⟩
      refine ⟨thm_count_cross hc, Or.inl ?_⟩
      unfold rightMean at hm
      rw [Barrier.d, hm, β.mu_i, sub_self]
    · rw [Finset.filter_eq_empty_iff.2, Finset.card_empty]
      · exact Nat.zero_le _
      · rintro t ht ⟨hc, hm⟩
        have := (thm_count_means hk hkn x hx i p hi hik _ _ (hrun t (Finset.mem_range.1 ht)).1
          (thm_count_cross hc) r hr).2
        unfold rightMean at hm
        exact hz (hm ▸ this)
  · unfold crossCountLeft
    by_cases hz : z < x r
    · have hz' : ∀ r' : Fin n, r'.val + 1 = p → x r' < 2 * x r - z := fun r' h => by
        rw [huniq r' h]; linarith
      obtain ⟨β⟩ := lem_1 hk hkn x hx i p hi hik hp hpn _ hz'
      refine thm_count_barrier hk hkn x hx T b hrun i p hi hik hp hpn _ hz' β _ ?_
      rintro t ⟨hc, hm⟩
      refine ⟨thm_count_cross hc, Or.inr ?_⟩
      have hadd := β.mu_add i β.A_lt β.lt_B r (hr.trans β.q_i.symm)
      have hmu := β.mu_i
      unfold leftMean at hm
      rw [Barrier.d, hm]
      linarith
    · rw [Finset.filter_eq_empty_iff.2, Finset.card_empty]
      · exact Nat.zero_le _
      · rintro t ht ⟨hc, hm⟩
        have := (thm_count_means hk hkn x hx i p hi hik _ _ (hrun t (Finset.mem_range.1 ht)).1
          (thm_count_cross hc) r hr).1
        unfold leftMean at hm
        exact hz (hm ▸ this)

end KMeansLine
