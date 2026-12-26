import Definitions.Def_RhoMinK_Door

namespace RhoMinK

theorem subst_nest_bounds (k : ℕ) (D B : Blk k) (hD : IsDoor D) (hB : IsBlock B) (L : ℕ)
    (hL : LLe B L) (hL2 : 2 ≤ L) :
    LLe (subst D B) (L + D.size - 1) ∧
    (∀ ρ : ℕ, RhoLe B ρ → RhoLe (subst D B) (max ρ (2 * L + D.size - 2))) := by sorry

end RhoMinK
