import Definitions.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

universe u

theorem runTime_four_le_card {V : Type u} [Fintype V] (G : SimpleGraph V) :
    runTime 4 G ≤ Nat.clog 3 (2 * Fintype.card V - 4) := by sorry

end Cycbp
