import Definitions.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

universe u

theorem runTime_le_one_of_card_four {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V = 4) : runTime 4 G ≤ 1 := by sorry

end Cycbp
