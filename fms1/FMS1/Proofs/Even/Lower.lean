import FMS1.Cycbp.Basic
import FMS1.Cycbp.Embed
import FMS1.Support.Even.RE
import FMS1.Support.Even.Lower.PdRunTime
import FMS1.Support.Even.Lower.EllArith

/-!
# Support `ev.lower`: lower bound of the even case of Theorem 1.2

For even `k ≥ 4` and `n` large, some graph on `Fin n` has running time at least `rE n k`
(paper: Theorem 4.3(2) with `G = P^Δ` on `ℓ(n,k) + 3` vertices, padded by isolated vertices).
-/

namespace Cycbp

theorem exists_rE_le_runTime (k : ℕ) (hk : 4 ≤ k) (heven : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ G : SimpleGraph (Fin n), rE n k ≤ runTime k G := by
  refine ⟨2 * k ^ 3, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := ellE_arith hk heven hn
  refine ⟨(PD (ellE n k)).map (Fin.castLEEmb h2), ?_⟩
  rw [runTime_map]
  exact pd_runTime_ge hk heven h1 h3 h4

end Cycbp
