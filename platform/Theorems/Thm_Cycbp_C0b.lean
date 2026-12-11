import Definitions.Def_Cycbp_LemmaC

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem C0b [Fintype V] {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) (hV : Fintype.card V = k)
    {v a b a' b' : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hab : a ≠ b)
    (hN : ∀ w, G.Adj v w → w = a ∨ w = b)
    (hNa : ∀ u, G.Adj a u → u = v ∨ u = a') (hNb : ∀ u, G.Adj b u → u = v ∨ u = b') :
    ∀ w, (step k G).Adj v w → w = a ∨ w = b := by sorry

end Cycbp
