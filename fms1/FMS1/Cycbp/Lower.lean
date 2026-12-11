/-
# The lower bound of the headline: max((k+1)/2, r(n,k)) ≤ M_{C_k}(n)

(k+1)/2 from the lollipop (Lemma C, `maxRunTime_ge_lollipop`); r(n,k) from the path for n ≥ 2k − 2
(`tau_path`); for k ≤ n ≤ 2k − 3, r(n,k) = 2 ≤ (k+1)/2.

Status: 0 `sorry`, 0 `axiom`.
-/
import FMS1.Cycbp.LemmaC
import FMS1.Cycbp.PathRound

namespace Cycbp

/-- **The lower half of the headline theorem.** For odd `k ≥ 5` and `n ≥ k`:
`max((k+1)/2, r(n,k)) ≤ M_{C_k}(n)`. -/
theorem maxRunTime_ge {k n : ℕ} (hk5 : 5 ≤ k) (hodd : Odd k) (hkn : k ≤ n) :
    max ((k + 1) / 2) (r n k) ≤ maxRunTime k n := by
  have hodd' : k % 2 = 1 := Nat.odd_iff.mp hodd
  have hC := maxRunTime_ge_lollipop hk5 hodd hkn
  refine max_le hC ?_
  by_cases hn : 2 * (k - 1) ≤ n
  · rw [← tau_path hk5 hodd' hn]
    exact runTime_le_maxRunTime k (SimpleGraph.pathGraph n)
  · -- n ≤ 2k − 3: r(n,k) ≤ 2 ≤ (k+1)/2
    have h2 : r n k ≤ 2 := (r_le_iff (by omega)).mpr (by have := sq_eq_F hk5; omega)
    omega

end Cycbp
