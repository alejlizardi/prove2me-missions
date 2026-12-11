import Definitions.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

theorem IsPathFn.hasKPath {k : ℕ} {f : ℕ → V} {x y : V} (h : IsPathFn G k f x y) :
    HasKPath G k x y := by sorry

end Cycbp
