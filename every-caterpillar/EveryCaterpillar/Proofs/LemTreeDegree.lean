import EveryCaterpillar.Support.ForestCount

namespace EveryCaterpillar

open SimpleGraph

/-- Counting edges between two vertex sets of a forest. Let `A` and `B` be disjoint vertex sets of a graph
`T` without cycles, `A` non-empty, such that every vertex of `A` has at least `m` neighbours in `B`.
Then `m |A| + 1 ≤ |A| + |B|`. -/
theorem lem_tree_degree {W : Type*} [Fintype W] (T : SimpleGraph W) (hT : T.IsAcyclic)
    (A B : Finset W) (hA : A.Nonempty) (hAB : Disjoint A B) (m : ℕ)
    (hm : ∀ a ∈ A, ∃ N ⊆ B, m ≤ N.card ∧ ∀ b ∈ N, T.Adj a b) :
    m * A.card + 1 ≤ A.card + B.card := by
  classical
  choose! N hNB hNm hNT using hm
  have h1 : m * A.card ≤ (A.sigma N).card := by
    rw [Finset.card_sigma, mul_comm, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ hNm
  have h2 : ((A.sigma N).image fun p => s(p.1, p.2)).card = (A.sigma N).card := by
    refine Finset.card_image_of_injOn ?_
    rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
    obtain ⟨ha, hb⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp)
    obtain ⟨hc, hd⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hq)
    rcases Sym2.eq_iff.1 h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · obtain rfl : a = c := h3
      obtain rfl : b = d := h4
      rfl
    · have h5 : a = d := h3
      exact absurd (h5 ▸ hNB c hc hd) (Finset.disjoint_left.1 hAB ha)
  have h3 := forest_card_edges_lt T hT (A ∪ B) (hA.mono Finset.subset_union_left)
    ((A.sigma N).image fun p => s(p.1, p.2))
    (by
      intro e he
      obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨ha, hb⟩ := Finset.mem_sigma.1 hp
      exact hNT a ha b hb)
    (by
      intro e he v hv
      obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨ha, hb⟩ := Finset.mem_sigma.1 hp
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact Finset.mem_union_left _ ha
      · exact Finset.mem_union_right _ (hNB a ha hb))
  rw [Finset.card_union_of_disjoint hAB] at h3
  omega

end EveryCaterpillar
