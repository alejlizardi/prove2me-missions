import Definitions.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false

universe u

variable {V : Type u} {k : ℕ}

theorem comp_lift (G : SimpleGraph V) (S : V → Prop) (hS : ∀ a b, S a → G.Reachable a b → S b) :
    ∀ i (a b : Subtype S), (proc k G i).Adj a b →
      (proc k (G.comap (Function.Embedding.subtype S)) i).Adj a b := by sorry

end Cycbp
