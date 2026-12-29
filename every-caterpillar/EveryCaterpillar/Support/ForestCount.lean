import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Counting edges of a forest
-/

namespace EveryCaterpillar

open SimpleGraph

/-- A set `E` of edges of a graph without cycles, all with both ends in the non-empty vertex set `X`, has
at most `|X| - 1` members. -/
theorem forest_card_edges_lt {W : Type*} (T : SimpleGraph W) (hT : T.IsAcyclic) (X : Finset W)
    (hX : X.Nonempty) (E : Finset (Sym2 W)) (hE : ∀ e ∈ E, e ∈ T.edgeSet)
    (hEX : ∀ e ∈ E, ∀ v ∈ e, v ∈ X) : E.card + 1 ≤ X.card := by
  classical
  haveI : Nonempty X := hX.to_subtype
  obtain ⟨F, hHF, -, hF⟩ := (connected_top (V := X)).exists_isTree_le_of_le_of_isAcyclic
    le_top (hT.induce (X : Set W))
  have h1 := hF.card_edgeFinset
  rw [Fintype.card_coe] at h1
  rw [← h1]
  refine Nat.succ_le_succ (le_trans (Finset.card_le_card ?_)
    (Finset.card_image_le (s := F.edgeFinset) (f := Sym2.map Subtype.val)))
  intro e he
  have h2 := hE e he
  have h3 := hEX e he
  induction e using Sym2.ind with
  | _ a b =>
    refine Finset.mem_image.2 ⟨s(⟨a, h3 a (by simp)⟩, ⟨b, h3 b (by simp)⟩), ?_, by simp⟩
    rw [mem_edgeFinset, mem_edgeSet]
    exact hHF h2

end EveryCaterpillar
