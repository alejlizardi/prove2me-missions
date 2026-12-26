import Definitions.Def_RhoMinK_Door
import Mathlib.Algebra.Group.Nat.Defs

namespace RhoMinK

theorem doorK_isDoor (k : ℕ) (hk : 2 ≤ k) : IsDoor (doorK k) ∧ (doorK k).size = 2 ^ k + 1 := by sorry

end RhoMinK
