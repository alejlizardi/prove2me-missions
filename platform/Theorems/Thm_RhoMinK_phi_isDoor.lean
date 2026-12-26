import Definitions.Def_RhoMinK_Door

namespace RhoMinK

theorem phi_isDoor (k : ℕ) (D : Blk k) (hD : IsDoor D) :
    IsDoor (phi D) ∧ (phi D).size = 2 * D.size - 1 := by sorry

end RhoMinK
