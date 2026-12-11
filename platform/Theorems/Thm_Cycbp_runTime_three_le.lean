import Definitions.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

theorem runTime_three_le (n : ℕ) (G : SimpleGraph (Fin n)) :
    runTime 3 G ≤ Nat.clog 2 (n - 1) := by sorry

end Cycbp
