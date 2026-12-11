import Definitions.Def_FMS1_Even_RE

namespace Cycbp

open SimpleGraph

theorem runTime_le_rE (k : ℕ) (hk : 4 ≤ k) (heven : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n), runTime k G ≤ rE n k := by sorry

end Cycbp
