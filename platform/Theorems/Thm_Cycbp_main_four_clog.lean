import Definitions.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

theorem main_four_clog (n : ℕ) (hn : 5 ≤ n) : maxRunTime 4 n = Nat.clog 3 (2 * n - 4) := by sorry

end Cycbp
