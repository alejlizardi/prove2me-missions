import Definitions.Def_RhoMinK_Door
import Mathlib.Algebra.Group.Nat.Defs

namespace RhoMinK

theorem inT_bounds (k : ℕ) (hk : 3 ≤ k) (B : Blk k) (h : ℕ) (hB : InT k B h) :
    IsBlock B ∧
    CPLe B (2 ^ k + 1) ∧
    CLe B (4 * (2 ^ k + 1) - 5) ∧
    LLe B ((6 * (2 ^ k + 1) - 8) * h + 2) ∧
    RhoLe B (max 2 ((12 * (2 ^ k + 1) - 16) * h + 4 - (2 ^ k + 1))) := by sorry

end RhoMinK
