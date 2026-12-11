/-
# Long shortest odd walks: sharper thresholds (needed at `k = 6`)

The published lemmas `FoldWalk.midwalk` / `FoldWalk.longwalk` split the long shortest odd walks at
`L + k³ ≤ (k-1)^i`, and `longwalk` assumes `2k³ ≤ (k-1)^{i-1}`, which is false at `k = 6`, `i = 4`.
Both are arithmetic wrappers around `FoldWalk.midpath` and `FoldWalk.long_chain`. Here the same two
lemmas are used with the threshold of the paper (FMS I, Claims 6.9–6.11; CT-EVEN, FINDINGS R1.7,
Lemma E12):

* `FoldWalk.midwalk'` (every even `k ≥ 4`): the walk is handled as soon as
  `2L + 4(k-1)² + (k-1)(k² - 6k + 4) < 2(k-1)^i + 2`;
* `FoldWalk.longwalk_six` (`k = 6`, `i ≥ 4`): the complementary range `5^i ≤ L + 59`, when both arms
  are short (`2c + 10 ≤ 5^i`, `2(L - c) + 10 ≤ 5^i`).

Status: 0 `sorry`, 0 `axiom`.
-/
import FMS1.Support.Even.Upper.NonBip

namespace Cycbp

universe u

/-- **Claim 6.9 with the sharp threshold.** -/
theorem FoldWalk.midwalk' {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) (hodd : Odd L) (hcL : c < L) (hL : L ≤ 2 * c + 1)
    (hne : u 0 ≠ u L) (hlarge : 4 * (k - 1) ^ 2 ≤ L) {i : ℕ} (hi : 2 ≤ i)
    (hmid : 2 * (L : ℤ) + 4 * ((k : ℤ) - 1) ^ 2 + ((k : ℤ) - 1) * ((k : ℤ) ^ 2 - 6 * k + 4) <
      2 * ((k : ℤ) - 1) ^ i + 2) :
    (proc k G i).Adj (u 0) (u L) := by
  obtain ⟨m, f, hp, hme, hm2, hmb⟩ := hf.midpath hk heven hodd hcL hL hne hlarge
  have hpos := hp.pos
  have hk4 : (4 : ℤ) ≤ k := by exact_mod_cast hk
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by push_cast [show 1 ≤ k by omega]; ring
  have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by push_cast [show 1 ≤ m by omega]; ring
  have hL1 : 1 ≤ L := by
    have : 1 ≤ 4 * (k - 1) ^ 2 := by
      have : 1 ≤ (k - 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    omega
  have hLm : ((L - 1 : ℕ) : ℤ) = (L : ℤ) - 1 := by push_cast [hL1]; ring
  set P : ℤ := ((k : ℤ) - 1) ^ (i - 1) with hP
  have hpowi : ((k : ℤ) - 1) ^ i = ((k : ℤ) - 1) * P := by
    rw [hP, ← pow_succ']; congr 1; omega
  rw [hpowi] at hmid
  have hmbZ : ((k : ℤ) - 1) * ((m : ℤ) - 1) ≤ (L : ℤ) - 1 + 2 * ((k : ℤ) - 1) ^ 2 := by
    have h' : (((k - 1) * (m - 1) : ℕ) : ℤ) ≤ ((L - 1 + 2 * (k - 1) ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hmb
    push_cast [hk1, hm1, hLm] at h'
    exact h'
  have hgt : (k : ℤ) ^ 2 - 6 * (k : ℤ) + 4 < 2 * (P - ((m - 1 : ℕ) : ℤ)) := by
    rw [hm1]
    by_contra hc
    push Not at hc
    have hB : (0 : ℤ) ≤ (k : ℤ) - 1 := by linarith
    have h2 := mul_le_mul_of_nonneg_left hc hB
    nlinarith [h2, hmbZ, hmid]
  have hev : Even (P - ((m - 1 : ℕ) : ℤ)) := by
    have hBodd : Odd ((k : ℤ) - 1) := by
      obtain ⟨r, hr⟩ := heven
      exact ⟨(r : ℤ) - 1, by rw [hr]; push_cast; ring⟩
    have hPodd : Odd P := hBodd.pow
    have hModd : Odd (((m - 1 : ℕ) : ℤ)) := by
      obtain ⟨r, hr⟩ := hme
      exact ⟨(r : ℤ) - 1, by rw [hm1, hr]; push_cast; ring⟩
    exact hPodd.sub_odd hModd
  have hsig := inSig_of_even_gt hk heven hev hgt
  have hadj : (PP k m (i - 1)).Adj (⟨0, hpos⟩ : Fin m) ⟨m - 1, by omega⟩ := by
    apply PP_adj_of_inSig_even hk heven hm2 (by omega)
    · show 0 < m - 1; omega
    · show InSig k (((k : ℤ) - 1) ^ (i - 1) - (((m - 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)))
      simpa [hP] using hsig
  have := topath (k := k) hp hadj
  rw [proc_proc, show i - 1 + 1 = i by omega] at this
  exact this

/-- **Claim 6.11 at `k = 6`**, for every round `i ≥ 4`. -/
theorem FoldWalk.longwalk_six {V : Type u} {G : SimpleGraph V} {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) (hodd : Odd L) (hcL : c < L) (hL : L ≤ 2 * c + 1) (hne : u 0 ≠ u L)
    {i : ℕ} (hi : 4 ≤ i) (hlong : 5 ^ i ≤ L + 59) (harm : 2 * c + 10 ≤ 5 ^ i)
    (harm' : 2 * (L - c) + 10 ≤ 5 ^ i) : (proc 6 G i).Adj (u 0) (u L) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 5 ^ (i - 1) := ⟨_, rfl⟩
  have hpow : 5 ^ i = 5 * B := by
    rw [hB, ← pow_succ']; congr 1; omega
  rw [hpow] at hlong harm harm'
  have hB125 : 125 ≤ B := by
    rw [hB]
    calc 125 = 5 ^ 3 := by norm_num
      _ ≤ 5 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hBodd : Odd B := by
    rw [hB]; exact Odd.pow (by decide)
  obtain ⟨β, hβ⟩ := hBodd
  obtain ⟨h, hh⟩ : ∃ h, 2 * h + 5 = B := ⟨β - 2, by omega⟩
  obtain ⟨lam, hlam⟩ := hodd
  obtain ⟨d, hd⟩ : ∃ d, L = c + 1 + d := ⟨L - 1 - c, by omega⟩
  have hdL : L - 1 - c = d := by omega
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = 1 := ⟨1, rfl⟩
  have htB : t * B = B := by rw [ht, one_mul]
  have htBZ : (t : ℤ) * (B : ℤ) = B := by exact_mod_cast htB
  -- the choice of `j0, j0'`
  obtain ⟨j0, j0', hj, hpar, hpar'⟩ : ∃ j0 j0' : ℕ,
      ((j0 = h ∧ j0' = h + 4) ∨ (j0 = h + 5 ∧ j0' + 1 = h)) ∧
      (∃ m : ℤ, (c : ℤ) - j0 - 2 = 2 * m) ∧ (∃ m : ℤ, (d : ℤ) - j0' - 2 = 2 * m) := by
    rcases Int.even_or_odd ((c : ℤ) - h - 2) with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨h, h + 4, Or.inl ⟨rfl, rfl⟩, ⟨m, by omega⟩, ⟨lam - m - h - 4, by push_cast; omega⟩⟩
    · exact ⟨h + 5, h - 1, Or.inr ⟨rfl, by omega⟩, ⟨m - 2, by push_cast; omega⟩,
        ⟨lam - m - h - 2, by push_cast [Nat.cast_sub (show 1 ≤ h by omega)]; omega⟩⟩
  have hjb : h ≤ j0 ∧ j0 ≤ h + 5 ∧ h ≤ j0' + 1 ∧ j0' ≤ h + 4 := by
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hjt : j0 + t * B < L - 1 - c := by rw [htB, hdL]; omega
  have hjt' : j0' + t * B < L - 1 - c := by rw [htB, hdL]; omega
  have hv : InSig 6 ((B : ℤ) - ((c : ℤ) - ((j0 : ℤ) + t * B))) := by
    obtain ⟨m, hm⟩ := hpar
    rw [htBZ, show (B : ℤ) - ((c : ℤ) - ((j0 : ℤ) + B)) = 2 * ((B : ℤ) - 1 - m) by omega]
    exact inSig_of_even_gt (k := 6) (by norm_num) ⟨3, rfl⟩ (even_two_mul _)
      (by push_cast; omega)
  have hw : InSig 6 ((B : ℤ) - (((L : ℤ) - 1 - c) - ((j0' : ℤ) + t * B))) := by
    obtain ⟨m, hm⟩ := hpar'
    rw [htBZ, show (B : ℤ) - (((L : ℤ) - 1 - c) - ((j0' : ℤ) + B)) = 2 * ((B : ℤ) - 1 - m) by
      push_cast [hd]; omega]
    exact inSig_of_even_gt (k := 6) (by norm_num) ⟨3, rfl⟩ (even_two_mul _)
      (by push_cast; omega)
  exact hf.long_chain (k := 6) (by norm_num) ⟨3, rfl⟩ hcL hL hne (i := i) (B := B) (h := h)
    (t := t) (j0 := j0) (j0' := j0') (by omega) (by rw [hB]) (by omega) (by omega)
    (by rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, by omega⟩
        · exact Or.inr ⟨by omega, h2⟩)
    hjt hjt' hv hw (by omega) (by omega)

end Cycbp
