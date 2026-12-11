import Definitions.Def_FMS1_Even_RE

namespace Cycbp

open SimpleGraph

theorem lower_four (n : ℕ) (hn : 5 ≤ n) : ∃ G : SimpleGraph (Fin n), rE n 4 ≤ runTime 4 G := by sorry

end Cycbp
