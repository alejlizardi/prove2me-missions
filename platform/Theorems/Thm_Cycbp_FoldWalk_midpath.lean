import Definitions.Def_FMS1_Even_Upper_NonBip_MidPath

namespace Cycbp

universe u

namespace MidPathAux

variable {V : Type u} {G : SimpleGraph V}

end MidPathAux

open MidPathAux in
theorem FoldWalk.midpath {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) (hodd : Odd L) (hcL : c < L) (hL : L ≤ 2 * c + 1)
    (hne : u 0 ≠ u L) (hlarge : 4 * (k - 1) ^ 2 ≤ L) :
    ∃ (m : ℕ) (f : ℕ → V), IsPathFn (proc k G 1) m f (u 0) (u L) ∧ Even m ∧ 2 * (k - 1) ≤ m ∧
      (k - 1) * (m - 1) ≤ L - 1 + 2 * (k - 1) ^ 2 := by sorry

end Cycbp
