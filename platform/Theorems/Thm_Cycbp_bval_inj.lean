import Definitions.Def_Cycbp_ChordBase

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

namespace Blk

end Blk

theorem bval_inj : ∀ (bs : List Blk), bs.Pairwise Disj → ∀ t₁ t₂, t₁ < btot bs → t₂ < btot bs →
    bval bs t₁ = bval bs t₂ → t₁ = t₂ := by sorry

end Cycbp
