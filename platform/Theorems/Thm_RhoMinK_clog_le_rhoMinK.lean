import Definitions.Def_RhoMinK_Basic
import Mathlib.Data.Nat.Log

namespace RhoMinK

theorem clog_le_rhoMinK (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    Nat.clog 2 (n + 1) ≤ rhoMinK k n := by sorry

end RhoMinK
