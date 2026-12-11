import Definitions.Def_FMS1_Even_Lower_Ell

namespace Cycbp

theorem ellE_arith {n k : ℕ} (hk : 4 ≤ k) (heven : Even k) (hn : 2 * k ^ 3 ≤ n) :
    k ^ 2 ≤ ellE n k ∧ ellE n k + 3 ≤ n ∧ 2 ≤ rE n k ∧
      2 * ellE n k + k ^ 2 = (k - 1) ^ (rE n k - 1) + 5 * k - 5 := by sorry

end Cycbp
