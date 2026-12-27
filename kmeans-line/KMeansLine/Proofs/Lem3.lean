import KMeansLine.Proofs.Lem2Core
import KMeansLine.Proofs.LemW
import KMeansLine.Proofs.LemS
import KMeansLine.Defs.Crossing
import KMeansLine.Defs.V

namespace KMeansLine

/-- Lemma 3 (loss of two). Let `0 < i < k`, `1 ≤ p ≤ n`, `z > x_p`, and let `β` be a barrier for
`(i, p, z)` as in Lemma 1. If in the step `b → b'` the cut `i` crosses the level `p`, in either
direction, and `d_{i+1} = 0` or `d_i = 0` (taken in the state `b` before the step), then
`V(b') ≤ V(b) - 2`, stated as `V(b') + 2 ≤ V(b)` to avoid natural subtraction. The point `x_p` is
`x r` for the `r : Fin n` with `r.val + 1 = p`. -/
theorem lem_3 {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (x : Fin n → ℝ) (hx : StrictMono x)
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

end KMeansLine
