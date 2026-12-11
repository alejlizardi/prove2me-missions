import Definitions.Def_Cycbp_ChordBase

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

namespace Blk

end Blk

section J

variable {k : ℕ}

theorem Jg_sig_adj (hk2 : 2 ≤ k) {j : ℕ} (hjk : j < k) (u v : Fin k) :
    (Jg k j).Adj (sigF (by omega) j u) (sigF (by omega) j v) ↔ (Jg k j).Adj u v := by sorry

end J

end Cycbp
