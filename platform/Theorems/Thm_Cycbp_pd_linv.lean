import Definitions.Def_FMS1_Even_Lower_PD
import Definitions.Def_FMS1_Even_Lower_Inv

namespace Cycbp

theorem pd_linv {k ℓ i : ℕ} (hk : 4 ≤ k) (heven : Even k) (hℓ : k - 1 ≤ ℓ) (hi : 1 ≤ i)
    {x y : Fin (ℓ + 3)} (h : (proc k (PD ℓ) i).Adj x y) :
    LInv k i (pidx ℓ x) (pidx ℓ y) := by sorry

end Cycbp
