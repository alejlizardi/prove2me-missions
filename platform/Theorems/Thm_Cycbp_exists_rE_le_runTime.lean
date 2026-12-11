import Definitions.Def_FMS1_Even_RE

namespace Cycbp

theorem exists_rE_le_runTime (k : ℕ) (hk : 4 ≤ k) (heven : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ G : SimpleGraph (Fin n), rE n k ≤ runTime k G := by sorry

end Cycbp
