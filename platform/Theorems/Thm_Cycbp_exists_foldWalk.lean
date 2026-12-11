import Definitions.Def_FMS1_Even_Upper_NonBip_Fold

namespace Cycbp

universe u

namespace ExistsFoldAux

end ExistsFoldAux

open ExistsFoldAux in
theorem exists_foldWalk {V : Type u} {G : SimpleGraph V} (hconn : G.Connected)
    (hnb : ¬ G.Colorable 2) {x y : V} (hxy : x ≠ y) :
    ∃ (u : ℕ → V) (L c : ℕ), FoldWalk G u L c ∧ Odd L ∧ c < L ∧ L ≤ 2 * c + 1 ∧
      ((u 0 = x ∧ u L = y) ∨ (u 0 = y ∧ u L = x)) := by sorry

end Cycbp
