import EveryCaterpillar.Defs.Cover
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace EveryCaterpillar

open SimpleGraph

/-- Edges of a tree sorted by a vertex cover `U`: the number of vertices of `T` is one more than the number
of edges inside `U` plus the sum of the numbers of exits of the vertices of `U`. -/
theorem lem_edge_count {W : Type*} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree) (U : Finset W)
    (hU : T.IsVertexCover (U : Set W)) :
    Fintype.card W = 1 + (T.induce (U : Set W)).edgeSet.ncard + ∑ u ∈ U, (exits T U u).card := by
  classical
  have hcard := hT.card_edgeFinset
  have hin : (T.induce (U : Set W)).edgeSet.ncard
      = ((T.induce (U : Set W)).edgeFinset.image (Sym2.map Subtype.val)).card := by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      ← Set.ncard_coe_finset, coe_edgeFinset]
  have hmem : ∀ u x, x ∈ exits T U u ↔ T.Adj u x ∧ x ∉ U := by
    intro u x
    simp [exits]
  have hout : ∑ u ∈ U, (exits T U u).card
      = (U.biUnion fun u => (exits T U u).image fun x => s(u, x)).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_image_of_injective]
      intro a b h
      exact Sym2.congr_right.1 h
    · intro u hu w hw huw
      refine Finset.disjoint_left.2 ?_
      intro e he he'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨y, hy, h⟩ := Finset.mem_image.1 he'
      rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
      · exact huw h.symm
      · exact ((hmem u x).1 hx).2 (h ▸ hw)
  have hsplit : T.edgeFinset = (T.induce (U : Set W)).edgeFinset.image (Sym2.map Subtype.val) ∪
      U.biUnion fun u => (exits T U u).image fun x => s(u, x) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
    rw [mem_edgeFinset, mem_edgeSet, Finset.mem_union]
    constructor
    · intro h
      by_cases ha : a ∈ U
      · by_cases hb : b ∈ U
        · left
          refine Finset.mem_image.2 ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
          rw [mem_edgeFinset, mem_edgeSet]
          exact h
        · right
          exact Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_image.2 ⟨b, (hmem a b).2 ⟨h, hb⟩, rfl⟩⟩
      · have hb : b ∈ U := by
          rcases hU h with h' | h'
          · exact absurd h' ha
          · exact h'
        right
        exact Finset.mem_biUnion.2
          ⟨b, hb, Finset.mem_image.2 ⟨a, (hmem b a).2 ⟨h.symm, ha⟩, Sym2.eq_swap⟩⟩
    · rintro (h | h)
      · obtain ⟨e, he, h⟩ := Finset.mem_image.1 h
        induction e using Sym2.ind with
        | _ x y =>
        rw [mem_edgeFinset, mem_edgeSet] at he
        have he' : T.Adj x.1 y.1 := he
        rw [← mem_edgeSet, ← h]
        exact he'
      · obtain ⟨u, -, h⟩ := Finset.mem_biUnion.1 h
        obtain ⟨x, hx, h⟩ := Finset.mem_image.1 h
        rw [← mem_edgeSet, ← h]
        exact ((hmem u x).1 hx).1
  have hdis : Disjoint ((T.induce (U : Set W)).edgeFinset.image (Sym2.map Subtype.val))
      (U.biUnion fun u => (exits T U u).image fun x => s(u, x)) := by
    refine Finset.disjoint_left.2 ?_
    intro e he he'
    obtain ⟨u, -, h⟩ := Finset.mem_biUnion.1 he'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨e, -, h⟩ := Finset.mem_image.1 he
    have hxe : x ∈ Sym2.map Subtype.val e := h ▸ Sym2.mem_mk_right u x
    obtain ⟨y, -, hy⟩ := Sym2.mem_map.1 hxe
    exact ((hmem u x).1 hx).2 (hy ▸ y.2)
  rw [hin, hout, ← hcard, hsplit, Finset.card_union_of_disjoint hdis]
  omega

end EveryCaterpillar
