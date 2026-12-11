import Definitions.Def_Cycbp_PathFn
import Definitions.Def_FMS1_Even_Lower_PD

namespace Cycbp

theorem pd_kpath_ends {k ℓ : ℕ} (hk : 4 ≤ k) (hℓ : k - 1 ≤ ℓ) {f : ℕ → Fin (ℓ + 3)}
    {x y : Fin (ℓ + 3)} (hf : IsPathFn (PD ℓ) k f x y) :
    (pidx ℓ x + (k - 1) = pidx ℓ y ∨ pidx ℓ y + (k - 1) = pidx ℓ x) ∨
    ((x.val = 0 ∨ x.val = ℓ + 1 ∨ x.val = k - 2) ∧
      (y.val = 0 ∨ y.val = ℓ + 1 ∨ y.val = k - 2)) := by sorry

end Cycbp
