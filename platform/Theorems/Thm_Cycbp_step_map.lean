import Definitions.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

theorem step_map (f : V ↪ W) (G : SimpleGraph V) (k : ℕ) :
    step k (G.map f) = (step k G).map f := by sorry

end Cycbp
