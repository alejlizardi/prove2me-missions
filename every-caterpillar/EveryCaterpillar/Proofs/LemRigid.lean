import EveryCaterpillar.Defs.Cover
import EveryCaterpillar.Support.CoverUnique
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace EveryCaterpillar

open SimpleGraph

/-- While nothing is joined outside, every copy uses the same cover. Let `T` be a tree with a vertex cover
`U` in which every vertex has at least two exits, framed by `φ` in `G`, and suppose no two vertices
outside `φ(U)` are adjacent in `G`. Let `ψ` be a copy of `T` through a pair `xy` with `x` or `y` in
`φ(U)`. Then `ψ(U) = φ(U)`. -/
theorem lem_rigid {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W) (hT : T.IsTree)
    (U : Finset W) (hU : T.IsVertexCover (U : Set W)) (h2 : ∀ u ∈ U, 2 ≤ (exits T U u).card)
    (φ : W → V) (G : SimpleGraph V) (hφ : IsFrame T U φ G)
    (hindep : ∀ v w, v ∉ φ '' (U : Set W) → w ∉ φ '' (U : Set W) → ¬ G.Adj v w)
    (x y : V) (hxy : x ∈ φ '' (U : Set W) ∨ y ∈ φ '' (U : Set W)) (ψ : W → V)
    (hψ : IsCopyThrough T G x y ψ) : ψ '' (U : Set W) = φ '' (U : Set W) := by
  classical
  obtain ⟨hinj, hadj, -⟩ := hψ
  have hmem : ∀ w, w ∈ Finset.univ.filter (fun w => ψ w ∈ φ '' (U : Set W)) ↔
      ψ w ∈ φ '' (U : Set W) := fun w => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hcov : T.IsVertexCover
      ((Finset.univ.filter fun w => ψ w ∈ φ '' (U : Set W) : Finset W) : Set W) := by
    intro a b hab
    rw [Finset.mem_coe, Finset.mem_coe, hmem, hmem]
    by_contra hn
    obtain ⟨ha, hb⟩ := not_or.1 hn
    rcases hadj a b hab with h | ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · exact hindep _ _ ha hb h
    · rw [h1] at ha
      rw [h2'] at hb
      exact hxy.elim ha hb
    · rw [h1] at ha
      rw [h2'] at hb
      exact hxy.elim hb ha
  have hcard : (Finset.univ.filter fun w => ψ w ∈ φ '' (U : Set W)).card ≤ U.card := by
    rw [← Finset.card_image_of_injective _ hinj]
    refine le_trans (Finset.card_le_card (t := U.image φ) fun v hv => ?_) Finset.card_image_le
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨u, hu, he⟩ := (hmem w).1 hw
    exact Finset.mem_image.2 ⟨u, Finset.mem_coe.1 hu, he⟩
  have hCU := cover_unique T hT.isAcyclic U _ h2 hcov hcard
  have hsub : U.image ψ ⊆ U.image φ := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    rw [← hCU] at hw
    obtain ⟨u, hu, he⟩ := (hmem w).1 hw
    exact Finset.mem_image.2 ⟨u, Finset.mem_coe.1 hu, he⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hφ.injective])
  rw [← Finset.coe_image, ← Finset.coe_image, heq]

end EveryCaterpillar
