import Definitions.Def_Cycbp_Extract
import Definitions.Def_Cycbp_CyclePend
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

namespace Cycbp

open SimpleGraph

universe u

namespace ShortAux

variable {V : Type u}

theorem walk_reach {G' : SimpleGraph V} (M : Finset V) {u v : V} (p : G'.Walk u v) :
    (∀ z ∈ p.support, z ∈ M) → ∀ (hu : u ∈ M) (z : V) (hz : z ∈ M), z ∈ p.support →
      (G'.comap (Function.Embedding.subtype (· ∈ M))).Reachable ⟨u, hu⟩ ⟨z, hz⟩ := by sorry

end ShortAux

end Cycbp
