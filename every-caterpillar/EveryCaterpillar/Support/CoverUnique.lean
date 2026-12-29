import EveryCaterpillar.Defs.Cover
import EveryCaterpillar.Proofs.LemTreeDegree

/-!
# A vertex cover with at least two exits everywhere is the only one of its size or smaller
-/

namespace EveryCaterpillar

open SimpleGraph

/-- Let `U` be a set of vertices of a forest `T`, each with at least two exits. A vertex cover `C` of `T`
with at most `|U|` vertices equals `U`. -/
theorem cover_unique {W : Type*} [Fintype W] (T : SimpleGraph W) (hT : T.IsAcyclic) (U C : Finset W)
    (h2 : ∀ u ∈ U, 2 ≤ (exits T U u).card) (hC : T.IsVertexCover (C : Set W))
    (hcard : C.card ≤ U.card) : C = U := by
  classical
  have hsub : U ⊆ C := by
    by_contra hn
    have hD : (U \ C).Nonempty := Finset.sdiff_nonempty.2 hn
    have h3 := lem_tree_degree T hT (U \ C) (C \ U) hD
      (Finset.disjoint_left.2 fun a h h' => (Finset.mem_sdiff.1 h').2 (Finset.mem_sdiff.1 h).1) 2
      (fun a ha => by
        obtain ⟨haU, haC⟩ := Finset.mem_sdiff.1 ha
        refine ⟨exits T U a, fun b hb => ?_, h2 a haU, fun b hb => ?_⟩
        · obtain ⟨-, h4, h5⟩ := Finset.mem_filter.1 hb
          rcases hC h4 with h6 | h6
          · exact absurd (Finset.mem_coe.1 h6) haC
          · exact Finset.mem_sdiff.2 ⟨Finset.mem_coe.1 h6, h5⟩
        · exact (Finset.mem_filter.1 hb).2.1)
    have h7 := Finset.card_sdiff_add_card_inter U C
    have h8 := Finset.card_sdiff_add_card_inter C U
    rw [Finset.inter_comm] at h8
    omega
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

end EveryCaterpillar
