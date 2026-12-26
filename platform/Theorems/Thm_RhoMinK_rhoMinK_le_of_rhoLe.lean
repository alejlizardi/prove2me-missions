import Definitions.Def_RhoMinK_Basic
import Definitions.Def_RhoMinK_Block

namespace RhoMinK

theorem rhoMinK_le_of_rhoLe (k : ℕ) (B : Blk k) (hB : IsBlock B) (ρ : ℕ) (hρ : RhoLe B ρ) :
    rhoMinK k B.size ≤ ρ := by sorry

end RhoMinK
