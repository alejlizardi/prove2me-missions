import Definitions.Def_Cycbp_Far

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

theorem topath {G : SimpleGraph V} {m t : ℕ} {f : ℕ → V} {x y : V} (hf : IsPathFn G m f x y)
    (h : (PP k m t).Adj ⟨0, hf.pos⟩ ⟨m - 1, by have := hf.pos; omega⟩) : (proc k G t).Adj x y := by sorry

end Cycbp
