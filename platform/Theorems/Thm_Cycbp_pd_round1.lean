import Definitions.Def_FMS1_Even_Lower_PD

namespace Cycbp

theorem pd_round1 {k ℓ : ℕ} (hk : 4 ≤ k) (hℓ : k - 1 ≤ ℓ) {x y : Fin (ℓ + 3)}
    (h : (proc k (PD ℓ) 1).Adj x y) :
    (pidx ℓ x + 1 = pidx ℓ y ∨ pidx ℓ y + 1 = pidx ℓ x ∨
      pidx ℓ x + (k - 1) = pidx ℓ y ∨ pidx ℓ y + (k - 1) = pidx ℓ x) ∨
    ((x.val = 0 ∨ x.val = ℓ + 1 ∨ x.val = k - 2) ∧
      (y.val = 0 ∨ y.val = ℓ + 1 ∨ y.val = k - 2)) := by sorry

end Cycbp
