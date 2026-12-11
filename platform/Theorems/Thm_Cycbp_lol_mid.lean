import Definitions.Def_Cycbp_LemmaC

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem lol_mid {k : ℕ} (hk : 5 ≤ k) :
    ∀ i (v : Fin k), 3 + i ≤ v.val → v.val + 2 + i ≤ k → Mid (proc k (lollipop k) (i + 1)) v := by sorry

end Cycbp
