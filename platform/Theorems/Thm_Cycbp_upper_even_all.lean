import Definitions.Def_FMS1_Even_RE

namespace Cycbp

open SimpleGraph

theorem upper_even_all {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {n : ℕ} (G : SimpleGraph (Fin n)) :
    runTime k G ≤ max (k / 2 + 1) (rE n k) := by sorry

end Cycbp
