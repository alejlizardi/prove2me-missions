import EveryCaterpillar.Defs.Cover
import EveryCaterpillar.Proofs.LemTreeDegree
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace EveryCaterpillar

open SimpleGraph

/-- Where a copy can place the cover. Let `T` be a tree with a vertex cover `U`, framed by `φ` in `G`, in
which every vertex has at least `δ` exits. Suppose every vertex outside `φ(U)` that is not adjacent to
all others has at most `δ - 3` neighbours outside `φ(U)`. Let `ψ` be a copy of `T` through a pair `xy`
that is no edge of `G`. Then `ψ` sends every vertex of `U` into `φ(U)` or to an outside vertex of full
degree, and both `x` and `y` lie in `φ(U)`. -/
theorem lem_count {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W) (hT : T.IsTree)
    (U : Finset W) (hU : T.IsVertexCover (U : Set W)) (φ : W → V) (G : SimpleGraph V)
    (hφ : IsFrame T U φ G) (δ : ℕ) (hδ : ∀ u ∈ U, δ ≤ (exits T U u).card)
    (hfew : ∀ v, v ∉ φ '' (U : Set W) → ¬ IsFullOutside U φ G v →
      (outsideNbrs U φ G v).card + 3 ≤ δ)
    (x y : V) (hxy : ¬ G.Adj x y) (ψ : W → V) (hψ : IsCopyThrough T G x y ψ) :
    (∀ u ∈ U, ψ u ∈ φ '' (U : Set W) ∨ IsFullOutside U φ G (ψ u)) ∧
      x ∈ φ '' (U : Set W) ∧ y ∈ φ '' (U : Set W) := by
  classical
  obtain ⟨hinj, hadj, a₀, b₀, hab₀, hx, hy⟩ := hψ
  -- `P` is the image of the cover, `D` the outside vertices of full degree
  obtain ⟨P, hP⟩ : ∃ P : Finset V, ∀ v, v ∈ P ↔ v ∈ φ '' (U : Set W) :=
    ⟨U.image φ, fun v => by rw [← Finset.mem_coe, Finset.coe_image]⟩
  have hPcard : P.card ≤ U.card := by
    refine le_trans (Finset.card_le_card (t := U.image φ) fun v hv => ?_) Finset.card_image_le
    rw [← Finset.mem_coe, Finset.coe_image]
    exact (hP v).1 hv
  obtain ⟨D, hD⟩ : ∃ D : Finset V, ∀ v, v ∈ D ↔ IsFullOutside U φ G v :=
    ⟨Finset.univ.filter fun v => IsFullOutside U φ G v, fun v => by simp⟩
  have hAempty : ∀ u ∈ U, ψ u ∈ P ∪ D := by
    by_contra hn
    push Not at hn
    obtain ⟨u₀, hu₀, hu₀'⟩ := hn
    have hA : (U.filter fun u => ψ u ∉ P ∪ D).Nonempty := ⟨u₀, Finset.mem_filter.2 ⟨hu₀, hu₀'⟩⟩
    -- the count of the images
    have hB : (U.filter fun u => ψ u ∈ P ∪ D).card +
        (Finset.univ.filter fun w => w ∉ U ∧ ψ w ∈ P ∪ D).card ≤ P.card + D.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun w h h' =>
        (Finset.mem_filter.1 h').2.1 (Finset.mem_filter.1 h).1),
        ← Finset.card_image_of_injective _ hinj]
      refine le_trans (Finset.card_le_card fun v hv => ?_) (Finset.card_union_le P D)
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
      rcases Finset.mem_union.1 hw with h | h
      · exact (Finset.mem_filter.1 h).2
      · exact (Finset.mem_filter.1 h).2.2
    have hsplit := Finset.card_filter_add_card_filter_not (s := U) (fun u => ψ u ∈ P ∪ D)
    have hdeg := lem_tree_degree T hT.isAcyclic (U.filter fun u => ψ u ∉ P ∪ D)
      (Finset.univ.filter fun w => w ∉ U ∧ ψ w ∈ P ∪ D) hA
      (Finset.disjoint_left.2 fun w h h' =>
        (Finset.mem_filter.1 h').2.1 (Finset.mem_filter.1 h).1) (D.card + 2) (fun u hu => by
        obtain ⟨huU, huA⟩ := Finset.mem_filter.1 hu
        have huP : ψ u ∉ P := fun h => huA (Finset.mem_union_left _ h)
        have huD : ψ u ∉ D := fun h => huA (Finset.mem_union_right _ h)
        have hf := hfew (ψ u) (fun h => huP ((hP _).2 h)) (fun h => huD ((hD _).2 h))
        have hDsub : D ⊆ outsideNbrs U φ G (ψ u) := fun z hz =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, ((hD z).1 hz).1,
            (((hD z).1 hz).2 _ (fun h => huD (by rw [h]; exact hz))).symm⟩
        have hO := Finset.card_sdiff_add_card_eq_card hDsub
        refine ⟨(exits T U u).filter fun w => ψ w ∈ P ∪ D, fun b hb => ?_, ?_, fun b hb => ?_⟩
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hb
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h1).2.2, h2⟩
        · have hsp := Finset.card_filter_add_card_filter_not (s := exits T U u)
            (fun w => ψ w ∈ P ∪ D)
          have hrest : ((exits T U u).filter fun w => ψ w ∉ P ∪ D).card ≤
              (outsideNbrs U φ G (ψ u) \ D).card + 1 := by
            rw [← Finset.card_image_of_injective _ hinj]
            refine le_trans (Finset.card_le_card
              (t := insert (if ψ u = x then y else x) (outsideNbrs U φ G (ψ u) \ D))
              fun v hv => ?_) (Finset.card_insert_le _ _)
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
            obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
            have h3 := (Finset.mem_filter.1 h1).2.1
            rcases hadj u w h3 with h | ⟨h4, h5⟩ | ⟨h4, h5⟩
            · refine Finset.mem_insert_of_mem (Finset.mem_sdiff.2
                ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h' => ?_, h⟩, fun h' => ?_⟩)
              · exact h2 (Finset.mem_union_left _ ((hP _).2 h'))
              · exact h2 (Finset.mem_union_right _ h')
            · rw [if_pos h4, h5]
              exact Finset.mem_insert_self _ _
            · have h6 : ψ u ≠ x := fun h => h3.ne (hinj (h.trans h5.symm))
              rw [if_neg h6, h5]
              exact Finset.mem_insert_self _ _
          have h9 := hδ u huU
          omega
        · exact (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).2.1)
    have hApos := hA.card_pos
    have hmul : D.card ≤ D.card * (U.filter fun u => ψ u ∉ P ∪ D).card :=
      Nat.le_mul_of_pos_right _ hApos
    rw [add_mul] at hdeg
    omega
  have h1 : ∀ u ∈ U, ψ u ∈ φ '' (U : Set W) ∨ IsFullOutside U φ G (ψ u) := fun u hu =>
    (Finset.mem_union.1 (hAempty u hu)).imp (hP _).1 (hD _).1
  -- an end of the new pair that is the image of a cover vertex puts both ends into the frame
  have key : ∀ a b, a ∈ U → T.Adj a b → ¬ G.Adj (ψ a) (ψ b) →
      ψ a ∈ φ '' (U : Set W) ∧ ψ b ∈ φ '' (U : Set W) := by
    intro a b ha hab hn
    have h2 : ψ a ∈ φ '' (U : Set W) :=
      (h1 a ha).resolve_right fun h => hn (h.2 _ (hinj.ne hab.ne'))
    refine ⟨h2, ?_⟩
    by_contra h3
    obtain ⟨u, hu, he⟩ := h2
    exact hn (he ▸ hφ.outer u (Finset.mem_coe.1 hu) _ h3)
  refine ⟨h1, ?_⟩
  subst hx hy
  rcases hU hab₀ with h | h
  · exact key a₀ b₀ (Finset.mem_coe.1 h) hab₀ hxy
  · exact (key b₀ a₀ (Finset.mem_coe.1 h) hab₀.symm fun h' => hxy h'.symm).symm

end EveryCaterpillar
