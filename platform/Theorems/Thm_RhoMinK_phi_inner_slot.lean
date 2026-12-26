import Definitions.Def_RhoMinK_Door

namespace RhoMinK

theorem phi_inner_slot (k : ℕ) (D : Blk k) (hD : IsDoor D) (M : List ℕ)
    (hM : ∀ y ∈ M, 1 ≤ y ∧ y + 2 ≤ D.size)
    (hP : NPC (plusAdj (phi D)) (D.size :: (M ++ [D.size - 1])))
    (hu : UsesEdge (D.size :: (M ++ [D.size - 1])) 1 2) : ∃ r, M = 1 :: r := by sorry

end RhoMinK
