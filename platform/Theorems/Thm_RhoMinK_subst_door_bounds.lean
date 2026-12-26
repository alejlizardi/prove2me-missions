import Definitions.Def_RhoMinK_Door

namespace RhoMinK

theorem subst_door_bounds (k : ℕ) (hk : 3 ≤ k) (D B : Blk k) (hD : IsDoor D) (hB : IsBlock B) :
    IsBlock (subst D B) ∧ CPLe (subst D B) D.size ∧
    (∀ c' : ℕ, CPLe B c' → CLe (subst D B) (max D.size (D.size - 2 + c'))) := by sorry

end RhoMinK
