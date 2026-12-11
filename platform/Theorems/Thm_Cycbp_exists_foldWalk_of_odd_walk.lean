import Definitions.Def_FMS1_Even_Upper_NonBip_Fold

namespace Cycbp

open SimpleGraph

universe u

theorem exists_foldWalk_of_odd_walk {V : Type u} [Fintype V] (G : SimpleGraph V) (x y : V)
    (hxy : x ≠ y) (w : G.Walk x y) (hw : Odd w.length) :
    ∃ (u : ℕ → V) (L c : ℕ), FoldWalk G u L c ∧ c < L ∧ Odd L ∧
      (L = 1 ∨ L + 5 ≤ 2 * Fintype.card V) ∧ u 0 = x ∧ u L = y := by sorry

end Cycbp
