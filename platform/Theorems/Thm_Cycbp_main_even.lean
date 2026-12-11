import Definitions.Def_FMS1_Even_RE

namespace Cycbp

open SimpleGraph

theorem main_even (k n : ℕ) (heven : Even k) (hk : 6 ≤ k) (hkn : k ≤ n) :
    maxRunTime k n = max (k / 2 + 1) (rE n k) := by sorry

end Cycbp
