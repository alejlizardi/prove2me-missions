import Definitions.Def_Cycbp_ChordBase

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

namespace Blk

end Blk

section Path

variable {k : ℕ} (hk : 0 < k) {G : SimpleGraph (Fin k)}

theorem bval_adj (hcyc : ∀ x, G.Adj (cv hk x) (cv hk (x + 1))) :
    ∀ bs : List Blk, (∀ b ∈ bs, 1 ≤ b.len) →
      bs.IsChain (fun b b' => G.Adj (cv hk b.last) (cv hk b'.s)) →
      ∀ t, t + 1 < btot bs → G.Adj (cv hk (bval bs t)) (cv hk (bval bs (t + 1))) := by sorry

end Path

end Cycbp
