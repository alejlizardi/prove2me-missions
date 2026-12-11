import Definitions.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

theorem hasKPath_map_iff (f : V ↪ W) (G : SimpleGraph V) (k : ℕ) (x y : V) :
    HasKPath (G.map f) k (f x) (f y) ↔ HasKPath G k x y := by sorry

end Cycbp
