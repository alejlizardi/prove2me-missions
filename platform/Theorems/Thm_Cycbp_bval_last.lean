import Definitions.Def_Cycbp_ChordBase

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

namespace Blk

end Blk

theorem bval_last : ∀ (bs : List Blk), (∀ b ∈ bs, 1 ≤ b.len) → bs ≠ [] →
    bval bs (btot bs - 1) = blast bs := by sorry

end Cycbp
