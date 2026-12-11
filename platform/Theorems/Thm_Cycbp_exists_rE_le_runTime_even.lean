import Definitions.Def_FMS1_Even_RE

namespace Cycbp

open SimpleGraph

theorem exists_rE_le_runTime_even {k n : ℕ} (hk : 6 ≤ k) (heven : Even k) (hn : k ≤ n)
    (hr : 5 ≤ rE n k) : ∃ G : SimpleGraph (Fin n), rE n k ≤ runTime k G := by sorry

end Cycbp
