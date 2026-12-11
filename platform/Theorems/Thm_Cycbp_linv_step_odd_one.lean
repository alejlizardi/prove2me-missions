import Definitions.Def_Cycbp_PathFn
import Definitions.Def_FMS1_Even_Lower_PD
import Definitions.Def_FMS1_Even_Lower_Inv
import Mathlib.Tactic.LinearCombination

namespace Cycbp

theorem linv_step_odd_one {k ℓ : ℕ} (hk : 4 ≤ k) (heven : Even k) (hℓ : k - 1 ≤ ℓ)
    {H : SimpleGraph (Fin (ℓ + 3))} {f : ℕ → Fin (ℓ + 3)} {x y : Fin (ℓ + 3)}
    (hf : IsPathFn H k f x y)
    (hinv : ∀ u v, H.Adj u v → LInv k 1 (pidx ℓ u) (pidx ℓ v))
    (htri : ∀ u v, H.Adj u v → Even (pidx ℓ u + pidx ℓ v) →
      (u.val = 0 ∨ u.val = ℓ + 1 ∨ u.val = k - 2) ∧ (v.val = 0 ∨ v.val = ℓ + 1 ∨ v.val = k - 2))
    (ho : ¬ Even (pidx ℓ x + pidx ℓ y)) :
    LInv k 2 (pidx ℓ x) (pidx ℓ y) := by sorry

end Cycbp
