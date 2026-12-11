import Definitions.Def_Cycbp_Extract
import Definitions.Def_Cycbp_CyclePend
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

namespace Cycbp.ShortAux
end Cycbp.ShortAux
open Cycbp Cycbp.ShortAux
open SimpleGraph
universe u
variable {V : Type u}

/-- Every vertex of a walk inside `M` is reachable from its start in the induced graph. -/
theorem solution {G' : SimpleGraph V} (M : Finset V) {u v : V} (p : G'.Walk u v) :
    (∀ z ∈ p.support, z ∈ M) → ∀ (hu : u ∈ M) (z : V) (hz : z ∈ M), z ∈ p.support →
      (G'.comap (Function.Embedding.subtype (· ∈ M))).Reachable ⟨u, hu⟩ ⟨z, hz⟩ := by
  induction p with
  | nil =>
    intro _ hu z hz hzs
    rw [Walk.support_nil, List.mem_singleton] at hzs
    subst hzs
    exact Reachable.refl _
  | @cons a b c h p ih =>
    intro hs ha z hz hzs
    have hb : b ∈ M := hs b (by simp)
    rw [Walk.support_cons, List.mem_cons] at hzs
    rcases hzs with rfl | hzs
    · exact Reachable.refl _
    · exact (Adj.reachable (show (G'.comap (Function.Embedding.subtype (· ∈ M))).Adj
        ⟨a, ha⟩ ⟨b, hb⟩ from h)).trans (ih (fun z hz => hs z (by simp [hz])) hb z hz hzs)
