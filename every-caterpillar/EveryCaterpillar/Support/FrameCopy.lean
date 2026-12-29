import EveryCaterpillar.Support.Copy

/-!
# Building a copy of `T` from a frame: only a part of the map has to be named
-/

namespace EveryCaterpillar

open SimpleGraph

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Frame completion. Let `U` be a vertex cover of `T`, `φ` injective, and let `f` be injective on a set
`A ⊇ U` of vertices of `T` and reach all points of `φ(U)` except possibly `p`. Let `a₀b₀` be an edge of
`T` inside `A`. If `f` sends the other edges of `T` between `U` and `A` to edges of `G`, and `f c` is
adjacent to all unused outside vertices whenever `c ∈ U` has a neighbour outside `A`, then `f a₀` and
`f b₀` are adjacent after one round. -/
theorem hStep_adj_of_partial {T : SimpleGraph W} {U A : Finset W}
    (hU : T.IsVertexCover (U : Set W)) (hn : Fintype.card W < Fintype.card V) {φ : W → V}
    {G : SimpleGraph V} (hUA : U ⊆ A) (f : W → V) (hf : Set.InjOn f A) (p : V)
    (hp : ∀ u ∈ U, φ u ≠ p → ∃ a ∈ A, f a = φ u) {a₀ b₀ : W} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ A)
    (hab : T.Adj a₀ b₀)
    (h1 : ∀ c ∈ U, ∀ d ∈ A, T.Adj c d → ¬ (c = a₀ ∧ d = b₀) → ¬ (c = b₀ ∧ d = a₀) →
      G.Adj (f c) (f d))
    (h2 : ∀ c ∈ U, ∀ d, d ∉ A → T.Adj c d → ∀ w, w ∉ φ '' (U : Set W) → (∀ a ∈ A, f a ≠ w) →
      G.Adj (f c) w) : (FMS1.hStep T G).Adj (f a₀) (f b₀) := by
  classical
  have hsub : U.image φ ∪ A.image f ⊆ insert p (A.image f) := by
    intro w hw
    rcases Finset.mem_union.1 hw with h | h
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
      by_cases e : φ u = p
      · exact Finset.mem_insert.2 (Or.inl e)
      · obtain ⟨a, ha, e'⟩ := hp u hu e
        exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨a, ha, e'⟩)
    · exact Finset.mem_insert_of_mem h
  have hc1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hc2 : (A.image f).card ≤ A.card := Finset.card_image_le
  have hc3 := Finset.card_add_card_compl (U.image φ ∪ A.image f)
  obtain ⟨ψ, hinj, hA, hB⟩ := exists_extend A f (U.image φ ∪ A.image f)ᶜ hf
    (fun a ha h => Finset.mem_compl.1 h
      (Finset.mem_union_right _ (Finset.mem_image_of_mem f ha))) (by omega)
  have key : ∀ c ∈ U, ∀ d, T.Adj c d → ¬ (c = a₀ ∧ d = b₀) → ¬ (c = b₀ ∧ d = a₀) →
      G.Adj (ψ c) (ψ d) := by
    intro c hc d hcd e1 e2
    rw [hA c (hUA hc)]
    by_cases hd : d ∈ A
    · rw [hA d hd]
      exact h1 c hc d hd hcd e1 e2
    · have hw := Finset.mem_compl.1 (hB d hd)
      refine h2 c hc d hd hcd _ ?_ ?_
      · rintro ⟨u, hu, e⟩
        exact hw (Finset.mem_union_left _ (Finset.mem_image.2 ⟨u, hu, e⟩))
      · intro a ha e
        exact hw (Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, ha, e⟩))
  rw [← hA a₀ ha₀, ← hA b₀ hb₀]
  refine hStep_adj_of_edge hinj hab fun c d hcd e1 e2 => ?_
  rcases hU hcd with h | h
  · exact key c h d hcd e1 e2
  · exact (key d h c hcd.symm (fun e => e2 ⟨e.2, e.1⟩) fun e => e1 ⟨e.2, e.1⟩).symm

end EveryCaterpillar
