import Definitions.Def_Cycbp_ChordBase

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

namespace Blk

end Blk

section Path

variable {k : ℕ} (hk : 0 < k) {G : SimpleGraph (Fin k)}

theorem step_adj_blocks (hk2 : 2 ≤ k) (hcyc : ∀ x, G.Adj (cv hk x) (cv hk (x + 1)))
    (b : Blk) (bs : List Blk) (lo : ℤ)
    (hlen : ∀ c ∈ b :: bs, 1 ≤ c.len) (htot : btot (b :: bs) = k)
    (hwin : ∀ c ∈ b :: bs, lo ≤ c.lo ∧ c.hi < lo + k)
    (hdisj : (b :: bs).Pairwise Disj)
    (hjump : (b :: bs).IsChain (fun c c' => G.Adj (cv hk c.last) (cv hk c'.s))) :
    (step k G).Adj (cv hk b.s) (cv hk (blast (b :: bs))) := by sorry

end Path

end Cycbp
