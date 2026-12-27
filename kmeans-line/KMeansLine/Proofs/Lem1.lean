import KMeansLine.Defs.Barrier
import KMeansLine.Proofs.MeanLemmas

namespace KMeansLine

/-- The clauses of a barrier for one pair of neighbouring levels `q < q'` and the real `ν`
between them. -/
def lem_1_Link {n : ℕ} (x : Fin n → ℝ) (q q' : ℕ) (ν : ℝ) : Prop :=
  q < q' ∧
  (∀ a c, a < c → c ≤ n → q ≤ a → q' ≤ c → ν < mean x a c) ∧
  (∀ a c, a < c → c ≤ n → a < q → c < q' → mean x a c < ν)

/-- The clauses of a barrier at one inner level. -/
def lem_1_Inner {n : ℕ} (x : Fin n → ℝ) (q : ℕ) (ν ν' : ℝ) : Prop :=
  1 ≤ q ∧ q ≤ n ∧ ∀ r : Fin n, r.val + 1 = q → ν + ν' = 2 * x r

/-- One step to the right. -/
theorem lem_1_stepR {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x) {q : ℕ} {ν : ℝ}
    (h1 : 1 ≤ q) (hn : q ≤ n) (hν : ∀ r : Fin n, r.val + 1 = q → x r < ν) :
    ∃ q', q' ≤ n + 1 ∧ lem_1_Link x q q' ν ∧ ∀ r : Fin n, r.val + 1 = q' → ν < x r := by
  classical
  have hex : ∃ r, q < r ∧ (r = n + 1 ∨ (r ≤ n ∧ ν < mean x q r)) :=
    ⟨n + 1, by omega, Or.inl rfl⟩
  obtain ⟨q', ⟨hq, hP⟩, hmin⟩ : ∃ q', (q < q' ∧ (q' = n + 1 ∨ (q' ≤ n ∧ ν < mean x q q'))) ∧
      ∀ r, r < q' → ¬ (q < r ∧ (r = n + 1 ∨ (r ≤ n ∧ ν < mean x q r))) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun r hr => Nat.find_min hex hr⟩
  have hq' : q' ≤ n + 1 := by omega
  refine ⟨q', hq', ⟨hq, ?_, ?_⟩, ?_⟩
  · intro a c hac hc ha hc'
    rcases hP with h | ⟨_, h⟩
    · omega
    · exact h.trans_le (mean_mono hx hq hac ha hc' hc)
  · intro a c hac hc ha hc'
    obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
    obtain ⟨e, rfl⟩ : ∃ e, q' = e + 1 := ⟨q' - 1, by omega⟩
    refine (mean_mono hx hac (show s < e by omega) (by omega) (by omega) (by omega)).trans_lt ?_
    have hs := mean_single x (⟨s, by omega⟩ : Fin n) rfl rfl
    have hs' := hν ⟨s, by omega⟩ rfl
    rw [← hs] at hs'
    rcases (show s + 1 ≤ e by omega).eq_or_lt with rfl | he
    · exact hs'
    · have hm : mean x (s + 1) e ≤ ν := by
        by_contra hcon
        exact hmin e (by omega) ⟨he, Or.inr ⟨by omega, not_le.1 hcon⟩⟩
      have h4 := mean_split x (show s ≤ s + 1 by omega) he.le
      have h6 : ((s + 1 : ℕ) : ℝ) < e := by exact_mod_cast he
      have h7 := mul_le_mul_of_nonneg_left hm (sub_nonneg.2 h6.le)
      push_cast at h4 h6 h7
      simp only at hs'
      refine lt_of_mul_lt_mul_left (a := (e : ℝ) - s) ?_ (by linarith)
      linarith
  · intro r hr
    rcases hP with h | ⟨_, h⟩
    · omega
    · exact h.trans_le (mean_le_last hx hq r hr)

/-- One step to the left. -/
theorem lem_1_stepL {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x) {q : ℕ} {ν : ℝ}
    (h1 : 1 ≤ q) (hn : q ≤ n) (hν : ∀ r : Fin n, r.val + 1 = q → ν < x r) :
    ∃ q', lem_1_Link x q' q ν ∧ ∀ r : Fin n, r.val + 1 = q' → x r < ν := by
  classical
  obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
  obtain ⟨q', hq, hP, hmax⟩ : ∃ q', q' ≤ s ∧ (q' ≠ 0 → mean x (q' - 1) s < ν) ∧
      ∀ r, q' < r → r ≤ s → ¬ (mean x (r - 1) s < ν) :=
    ⟨Nat.findGreatest (fun r => mean x (r - 1) s < ν) s, Nat.findGreatest_le _,
      fun h => Nat.findGreatest_of_ne_zero rfl h,
      fun r h h' => Nat.findGreatest_is_greatest h h'⟩
  refine ⟨q', ⟨by omega, ?_, ?_⟩, ?_⟩
  · intro a c hac hc ha hc'
    refine lt_of_lt_of_le ?_ (mean_mono hx (show q' < s + 1 by omega) hac ha hc' hc)
    have hs := mean_single x (⟨s, by omega⟩ : Fin n) rfl rfl
    have hs' := hν ⟨s, by omega⟩ rfl
    rw [← hs] at hs'
    simp only at hs'
    rcases hq.eq_or_lt with rfl | he
    · exact hs'
    · have hm : ν ≤ mean x q' s := not_lt.1 (hmax (q' + 1) (by omega) (by omega))
      have h4 := mean_split x hq (show s ≤ s + 1 by omega)
      have h6 : (q' : ℝ) < s := by exact_mod_cast he
      have h7 := mul_le_mul_of_nonneg_left hm (sub_nonneg.2 h6.le)
      push_cast at h4 h6 h7
      refine lt_of_mul_lt_mul_left (a := (s : ℝ) + 1 - q') ?_ (by linarith)
      linarith
  · intro a c hac hc ha hc'
    exact (mean_mono hx hac (show q' - 1 < s by omega) (by omega) (by omega)
      (by omega)).trans_lt (hP (by omega))
  · intro r hr
    exact (mean_ge_first hx (show q' - 1 < s by omega) (by omega) r (by omega)).trans_lt
      (hP (by omega))

/-- The right half of the barrier, from the index `j` on. -/
theorem lem_1_right {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x) (k : ℕ) :
    ∀ d j q : ℕ, ∀ ν : ℝ, j + d + 1 = k → 1 ≤ q → q ≤ n →
      (∀ r : Fin n, r.val + 1 = q → x r < ν) →
      ∃ (B : ℕ) (Q : ℕ → ℕ) (mu : ℕ → ℝ), j < B ∧ B ≤ k ∧ Q j = q ∧ mu (j + 1) = ν ∧
        (∀ l, j ≤ l → l < B → lem_1_Link x (Q l) (Q (l + 1)) (mu (l + 1))) ∧
        (∀ l, j < l → l < B → lem_1_Inner x (Q l) (mu l) (mu (l + 1))) ∧
        (Q B = n + 1 ∨ (B = k ∧ Q k ≤ n)) := by
  intro d
  induction d with
  | zero =>
    intro j q ν hj h1 hn hν
    obtain ⟨q', hq', hL, -⟩ := lem_1_stepR hx h1 hn hν
    refine ⟨j + 1, fun l => if l = j then q else q', fun _ => ν, by omega, by omega, by simp, rfl,
      ?_, fun l _ _ => by omega, ?_⟩
    · intro l h h'
      obtain rfl : l = j := by omega
      simpa using hL
    · subst hj
      simp
      omega
  | succ d ih =>
    intro j q ν hj h1 hn hν
    obtain ⟨q', hq', hL, hr⟩ := lem_1_stepR hx h1 hn hν
    have hlt := hL.1
    rcases hq'.eq_or_lt with he | hlt'
    · refine ⟨j + 1, fun l => if l = j then q else q', fun _ => ν, by omega, by omega, by simp,
        rfl, ?_, fun l _ _ => by omega, Or.inl (by simpa using he)⟩
      intro l h h'
      obtain rfl : l = j := by omega
      simpa using hL
    · have hr' := hr ⟨q' - 1, by omega⟩ (by simp only; omega)
      obtain ⟨B, Q, mu, hB, hBk, hQ, hmu, hlink, hinner, hend⟩ :=
        ih (j + 1) q' (2 * x ⟨q' - 1, by omega⟩ - ν) (by omega) (by omega) (by omega) (by
          intro r hr2
          rw [show r = ⟨q' - 1, by omega⟩ from Fin.ext (by simp only; omega)]
          linarith)
      refine ⟨B, fun l => if l = j then q else Q l, fun l => if l = j + 1 then ν else mu l,
        by omega, hBk, by simp, by simp, ?_, ?_, ?_⟩
      · intro l h h'
        rcases h.eq_or_lt with rfl | h
        · simpa [hQ] using hL
        · simpa [show l ≠ j by omega, show l + 1 ≠ j by omega] using hlink l h h'
      · intro l h h'
        rcases (show j + 1 ≤ l from h).eq_or_lt with rfl | h2
        · simp only [Nat.succ_ne_self, if_false, if_true, hQ, hmu]
          refine ⟨by omega, by omega, fun r hr2 => ?_⟩
          rw [show r = ⟨q' - 1, by omega⟩ from Fin.ext (by simp only; omega)]
          ring
        · simpa [show l ≠ j by omega, show l ≠ j + 1 by omega] using hinner l h2 h'
      · simpa [show B ≠ j by omega, show k ≠ j by omega] using hend

/-- The left half of the barrier, up to the index `j`. -/
theorem lem_1_left {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x) :
    ∀ m q : ℕ, ∀ ν : ℝ, 1 ≤ q → q ≤ n →
      (∀ r : Fin n, r.val + 1 = q → ν < x r) →
      ∃ (A : ℕ) (Q : ℕ → ℕ) (mu : ℕ → ℝ), A < m + 1 ∧ Q (m + 1) = q ∧ mu (m + 1) = ν ∧
        (∀ l, A ≤ l → l < m + 1 → lem_1_Link x (Q l) (Q (l + 1)) (mu (l + 1))) ∧
        (∀ l, A < l → l < m + 1 → lem_1_Inner x (Q l) (mu l) (mu (l + 1))) ∧
        (Q A = 0 ∨ (A = 0 ∧ 1 ≤ Q 0)) := by
  intro m
  induction m with
  | zero =>
    intro q ν h1 hn hν
    obtain ⟨q', hL, -⟩ := lem_1_stepL hx h1 hn hν
    refine ⟨0, fun l => if l = 0 then q' else q, fun _ => ν, by omega, by simp, rfl,
      ?_, fun l _ _ => by omega, ?_⟩
    · intro l h h'
      obtain rfl : l = 0 := by omega
      simpa using hL
    · simp
      omega
  | succ m ih =>
    intro q ν h1 hn hν
    obtain ⟨q', hL, hr⟩ := lem_1_stepL hx h1 hn hν
    have hlt := hL.1
    rcases Nat.eq_zero_or_pos q' with he | hpos
    · refine ⟨m + 1, fun l => if l = m + 1 then q' else q, fun _ => ν, by omega, by simp, rfl,
        ?_, fun l _ _ => by omega, Or.inl (by simpa using he)⟩
      intro l h h'
      obtain rfl : l = m + 1 := by omega
      simpa using hL
    · have hr' := hr ⟨q' - 1, by omega⟩ (by simp only; omega)
      obtain ⟨A, Q, mu, hA, hQ, hmu, hlink, hinner, hend⟩ :=
        ih q' (2 * x ⟨q' - 1, by omega⟩ - ν) (by omega) (by omega) (by
          intro r hr2
          rw [show r = ⟨q' - 1, by omega⟩ from Fin.ext (by simp only; omega)]
          linarith)
      refine ⟨A, fun l => if l = m + 1 + 1 then q else Q l,
        fun l => if l = m + 1 + 1 then ν else mu l, by omega, by simp, by simp, ?_, ?_, ?_⟩
      · intro l h h'
        rcases (show l ≤ m + 1 by omega).eq_or_lt with rfl | h2
        · simpa [hQ] using hL
        · simpa [show l ≠ m + 1 + 1 by omega, show l ≠ m + 1 by omega] using hlink l h h2
      · intro l h h'
        rcases (show l ≤ m + 1 by omega).eq_or_lt with rfl | h2
        · simp only [show m + 1 ≠ m + 1 + 1 by omega, if_false, if_true, hQ, hmu]
          refine ⟨by omega, by omega, fun r hr2 => ?_⟩
          rw [show r = ⟨q' - 1, by omega⟩ from Fin.ext (by simp only; omega)]
          ring
        · simpa [show l ≠ m + 1 + 1 by omega, show l ≠ m + 1 by omega] using hinner l h h2
      · simpa [show A ≠ m + 1 + 1 by omega] using hend

/-- Lemma 1 (barrier). Let `0 < i < k`, `1 ≤ p ≤ n` and `z > x_p`. Then there is a barrier for
`(i, p, z)`: indices `A < i < B`, integers `q_A < ... < q_B` and reals `mu_{A+1}, ..., mu_B` with
the properties (a), (b), (c) listed in `Barrier`. The point `x_p` is `x r` for the `r : Fin n` with
`r.val + 1 = p`. -/
theorem lem_1 {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (x : Fin n → ℝ) (hx : StrictMono x)
    (i p : ℕ) (hi : 0 < i) (hik : i < k) (hp : 1 ≤ p) (hpn : p ≤ n)
    (z : ℝ) (hz : ∀ r : Fin n, r.val + 1 = p → x r < z) :
    Nonempty (Barrier x k i p z) := by
  have hm := hx.monotone
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  have hz' := hz ⟨p - 1, by omega⟩ (by simp only; omega)
  obtain ⟨B, QR, muR, hB, hBk, hQR, hmuR, hlinkR, hinnerR, hendR⟩ :=
    lem_1_right hm k (k - (m + 1) - 1) (m + 1) p z (by omega) hp hpn hz
  obtain ⟨A, QL, muL, hA, hQL, hmuL, hlinkL, hinnerL, hendL⟩ :=
    lem_1_left hm m p (2 * x ⟨p - 1, by omega⟩ - z) hp hpn (by
      intro r hr
      rw [show r = ⟨p - 1, by omega⟩ from Fin.ext (by simp only; omega)]
      linarith)
  obtain ⟨Q, hQ1, hQ2⟩ : ∃ Q : ℕ → ℕ, (∀ l, l ≤ m + 1 → Q l = QL l) ∧
      ∀ l, m + 1 ≤ l → Q l = QR l := by
    refine ⟨fun l => if l ≤ m + 1 then QL l else QR l, fun l h => if_pos h, fun l h => ?_⟩
    rcases h.eq_or_lt with rfl | h
    · simp [hQL, hQR]
    · exact if_neg (by omega)
  obtain ⟨mu, hmu1, hmu2⟩ : ∃ mu : ℕ → ℝ, (∀ l, l ≤ m + 1 → mu l = muL l) ∧
      ∀ l, m + 1 < l → mu l = muR l :=
    ⟨fun l => if l ≤ m + 1 then muL l else muR l, fun l h => if_pos h,
      fun l h => if_neg (by omega)⟩
  have hlink : ∀ l, A ≤ l → l < B → lem_1_Link x (Q l) (Q (l + 1)) (mu (l + 1)) := by
    intro l h h'
    rcases lt_or_ge l (m + 1) with h2 | h2
    · rw [hQ1 l h2.le, hQ1 (l + 1) h2, hmu1 (l + 1) h2]
      exact hlinkL l h h2
    · rw [hQ2 l h2, hQ2 (l + 1) (by omega), hmu2 (l + 1) (by omega)]
      exact hlinkR l h2 h'
  have hinner : ∀ l, A < l → l < B → lem_1_Inner x (Q l) (mu l) (mu (l + 1)) := by
    intro l h h'
    rcases lt_trichotomy l (m + 1) with h2 | rfl | h2
    · rw [hQ1 l h2.le, hmu1 l h2.le, hmu1 (l + 1) h2]
      exact hinnerL l h h2
    · rw [hQ1 _ le_rfl, hmu1 _ le_rfl, hmu2 _ (Nat.lt_succ_self _), hQL, hmuL, hmuR]
      refine ⟨hp, hpn, fun r hr => ?_⟩
      rw [show r = ⟨p - 1, by omega⟩ from Fin.ext (by simp only; omega)]
      ring
    · rw [hQ2 l h2.le, hmu2 l h2, hmu2 (l + 1) (by omega)]
      exact hinnerR l h2 h'
  exact ⟨{
    A := A
    B := B
    q := Q
    mu := mu
    A_lt := hA
    lt_B := hB
    B_le := hBk
    q_lt := fun j h h' => (hlink j h h').1
    q_i := (hQ1 _ le_rfl).trans hQL
    q_mem := fun j h h' => ⟨(hinner j h h').1, (hinner j h h').2.1⟩
    mu_i := (hmu2 _ (Nat.lt_succ_self _)).trans hmuR
    mu_add := fun j h h' => (hinner j h h').2.2
    left_end := by
      rw [hQ1 A hA.le, hQ1 0 (by omega)]
      exact hendL
    right_end := by
      rw [hQ2 B hB.le, hQ2 k (by omega)]
      exact hendR
    lt_mean := fun j h h' => (hlink j h h').2.1
    mean_lt := fun j h h' => (hlink j h h').2.2 }⟩

end KMeansLine
