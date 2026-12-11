import Definitions.Def_Cycbp_Far

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

theorem far_pairs (hk5 : 5 ≤ k) (hko : k % 2 = 1) {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} {x y : V}
    (hf : IsPathFn G m f x y) (hkm : k ≤ m) :
    (proc k G (max ((k + 1) / 2) (r m k))).Adj x y := by sorry

end Cycbp
