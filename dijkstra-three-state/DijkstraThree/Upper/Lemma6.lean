import DijkstraThree.Upper.WordTools

namespace DijkstraThree.Up

theorem lemma6_tail (v : List Sym) :
    -(wPos v : ℚ) + 2 * lr v ≤ (v.count .L : ℚ) * v.count .R + (v.count .R : ℚ) * (v.count .R - 1) / 2
      - (v.count .L : ℚ) * (v.count .L - 1) / 2 + (v.count .R : ℚ) * v.count .O := by
  induction v with
  | nil => simp [wPos, lr]
  | cons a v ih =>
    have hl : (v.length : ℚ) = v.count .L + v.count .R + v.count .O := by exact_mod_cast len_eq v
    have h1 : (0 : ℚ) ≤ v.count .R := by positivity
    have h2 : (0 : ℚ) ≤ v.count .O := by positivity
    cases a <;> simp [wPos, lr, Sym.sgn, hl] <;> nlinarith

/-- Lemma 6: `-Pos + 2 LR(v) ≤ st + h[x = L, q = 0]`. -/
theorem up_lemma6 (w : List Sym) (hw : 1 ≤ letters w) :
    -(wPos w : ℚ) + 2 * lr (rest w) ≤ st (fst w) w.length (nL w) (nR w) (nO w)
      + (if fst w = .L ∧ nR w = 0 then (nO w : ℚ) else 0) := by
  obtain ⟨k, h, hx⟩ := word_split w hw
  have h1 := fro (letters_holes k) hx (rest w)
  rw [← h] at h1
  obtain ⟨-, -, -, -, h5, h6⟩ := h1
  have ht := lemma6_tail (rest w)
  have hp : wPos w = (fst w).sgn * (rest w).length + wPos (rest w) := by
    have h0 : wPos (holes k) = 0 := by
      clear h h5 h6
      induction k with
      | zero => rfl
      | succ k ih => rw [holes, List.replicate_succ, wPos, ih]; simp [Sym.sgn]
    conv_lhs => rw [h]
    rw [wPos_append, bal_holes, h0, wPos]; ring
  have hl : ((rest w).length : ℚ) = (rest w).count .L + (rest w).count .R + (rest w).count .O := by
    exact_mod_cast len_eq (rest w)
  have hk : ((holes k).count .O : ℤ) = k := by simp [holes]
  have hk0 : (0 : ℚ) ≤ k := by positivity
  rw [hp, h5, h6, hk]
  unfold nL nR st
  generalize wPos (rest w) = P at *
  generalize lr (rest w) = Q at *
  have hc : (0 : ℚ) ≤ (rest w).count .O := by positivity
  rcases hx with hx | hx <;> rw [hx]
  · rcases Nat.eq_zero_or_pos ((rest w).count .R) with h0 | h0
    · simp [h0, Sym.sgn, hl] at ht ⊢; nlinarith
    · have : (1 : ℚ) ≤ (rest w).count .R := by exact_mod_cast h0
      have h0' : (rest w).count .R ≠ 0 := by omega
      simp only [Sym.sgn, Nat.cast_eq_zero, h0', and_false, if_false, if_true]
      push_cast
      rw [hl]
      nlinarith [mul_nonneg hk0 (sub_nonneg.2 this)]
  · have : (0 : ℚ) ≤ (rest w).count .R := by positivity
    simp [Sym.sgn, hl]; nlinarith [mul_nonneg hk0 this]

end DijkstraThree.Up
