import Definitions.Def_Cycbp_ChordBase

namespace Cycbp

open SimpleGraph

variable {k : ℕ}

theorem chord_bip (hk6 : 6 ≤ k) (hke : k % 2 = 0) {j : ℕ} (hj3 : 3 ≤ j) (hjo : j % 2 = 1)
    (hjh : 2 * j ≤ k) (u v : Fin k) (huv : (u.val + v.val) % 2 = 1) :
    (JJ k j ((k - j) / 2 + 1)).Adj u v := by sorry

end Cycbp
