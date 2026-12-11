import Definitions.Def_Cycbp_LemmaC

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem lol_forced {k : ℕ} (hk : 5 ≤ k) {f : ℕ → Fin k} {z y : Fin k}
    (hf : IsPathFn (lollipop k) k f z y) (hz : z.val = k - 1) :
    ∀ t, t + 3 ≤ k → (f t).val = k - 1 - t := by sorry

end Cycbp
