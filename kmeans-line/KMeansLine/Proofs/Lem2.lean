import KMeansLine.Proofs.Lem2Core
import KMeansLine.Proofs.LemW
import KMeansLine.Proofs.LemS
import KMeansLine.Defs.V

namespace KMeansLine

/-- Lemma 2 (sign changes). Let `0 < i < k`, `1 ≤ p ≤ n`, `z > x_p`, and let `β` be a barrier for
`(i, p, z)` as in Lemma 1. If `b → b'` is a step then `V(b') ≤ V(b)`. The point `x_p` is `x r` for
the `r : Fin n` with `r.val + 1 = p`. -/
theorem lem_2 {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (x : Fin n → ℝ) (hx : StrictMono x)
    (i p : ℕ) (hi : 0 < i) (hik : i < k) (hp : 1 ≤ p) (hpn : p ≤ n)
    (z : ℝ) (hz : ∀ r : Fin n, r.val + 1 = p → x r < z) (β : Barrier x k i p z)
    (b b' : State n k) (hstep : IsStep x b b') :
    V β b' ≤ V β b := by
  obtain ⟨hA, hB, hpos, hneg, hs⟩ := lem_2_core hk hkn x hx β b b' hstep
  have hAB : β.A ≤ β.B := (β.A_lt.trans β.lt_B).le
  obtain ⟨phi, hmaps, hmono, -, hphi⟩ :=
    (lem_S β.A β.B hAB (β.sign b) (β.sign b') (β.d b) hA hB hpos hneg hs).1
  unfold V
  rw [lem_2_changes_congr β.A β.B (β.sign b') (β.sign b ∘ phi) hphi]
  exact (lem_W β.A β.B hAB (β.sign b) phi hmaps hmono).1

end KMeansLine
