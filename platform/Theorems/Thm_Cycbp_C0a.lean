import Definitions.Def_Cycbp_LemmaC

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem C0a [Fintype V] {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (hV : Fintype.card V = k)
    {v a b : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hN : ∀ w, G.Adj v w → w = a ∨ w = b)
    (hab : ¬ G.Adj a b) : ¬ (step k G).Adj a b := by sorry

end Cycbp
