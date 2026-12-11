import Definitions.Def_Cycbp_ChordBase

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

namespace Blk

end Blk

section Use

variable {k : ℕ}

theorem JJ_blocks (hk2 : 2 ≤ k) {j i : ℕ} (b : Blk) (bs : List Blk) (lo : ℤ) (x y : ℤ)
    (hlen : ∀ c ∈ b :: bs, 1 ≤ c.len) (htot : btot (b :: bs) = k)
    (hwin : ∀ c ∈ b :: bs, lo ≤ c.lo ∧ c.hi < lo + k)
    (hdisj : (b :: bs).Pairwise Disj)
    (hjump : (b :: bs).IsChain (fun c c' => (JJ k j i).Adj (cv (by omega) c.last) (cv (by omega) c'.s)))
    (hx : x = b.s ∨ x + k = b.s ∨ x = b.s + k)
    (hy : y = blast (b :: bs) ∨ y + k = blast (b :: bs) ∨ y = blast (b :: bs) + k) :
    (JJ k j (i + 1)).Adj (cv (by omega) x) (cv (by omega) y) := by sorry

end Use

end Cycbp
