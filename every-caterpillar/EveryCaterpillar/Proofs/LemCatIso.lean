import EveryCaterpillar.Defs.Caterpillar
import EveryCaterpillar.Defs.Cat
import EveryCaterpillar.Support.CatGraph
import EveryCaterpillar.Support.SpineLeaf

namespace EveryCaterpillar

open SimpleGraph

/-- Every caterpillar is one of the concrete graphs `Cat k l`. If `T` is a caterpillar whose spine has `k`
vertices (`k ≥ 1`), then there are leaf counts `l` such that `T` is isomorphic to `Cat k l`, and the
first and the last spine vertex have at least one leaf. -/
theorem lem_cat_iso {W : Type*} [Finite W] (T : SimpleGraph W) (k : ℕ)
    (hT : IsCaterpillarOfSpine T k) :
    ∃ l : ℕ → ℕ, 1 ≤ l 0 ∧ 1 ≤ l (k - 1) ∧ Nonempty (T ≃g Cat k l) := by
  obtain ⟨v, h⟩ := hT
  have hk := h.one_le
  let l : ℕ → ℕ := fun i => if hi : i < k then leafCount T (v ⟨i, hi⟩) else 0
  have hl : ∀ i : Fin k, l i = leafCount T (v i) := fun i => dif_pos i.isLt
  have he : ∀ i : Fin k, Nonempty (Fin (l i) ≃ {u // T.Adj (v i) u ∧ IsLeaf T u}) := by
    intro i
    exact ⟨(Finite.equivFinOfCardEq (hl i).symm).symm⟩
  let e : ∀ i : Fin k, Fin (l i) ≃ {u // T.Adj (v i) u ∧ IsLeaf T u} := fun i => (he i).some
  let f : CatVert k l → W := Sum.elim v fun x => (e x.1 x.2).1
  have hx : ∀ x : (Σ i : Fin k, Fin (l i)), T.Adj (v x.1) (f (.inr x)) ∧ IsLeaf T (f (.inr x)) :=
    fun x => (e x.1 x.2).2
  have hv : ∀ i, ¬ IsLeaf T (v i) := fun i => (h.mem_range_iff _).1 ⟨i, rfl⟩
  have hinj : Function.Injective f := by
    rintro (i | x) (j | y) hxy
    · exact congrArg Sum.inl (h.injective hxy)
    · exact absurd ((show v i = f (.inr y) from hxy) ▸ (hx y).2) (hv i)
    · exact absurd ((show v j = f (.inr x) from hxy.symm) ▸ (hx x).2) (hv j)
    · have h1 : x.1 = y.1 :=
        (spine_leaf_unique h _ (hx x).2).unique (hx x).1 (hxy ▸ (hx y).1)
      rcases x with ⟨i, a⟩
      rcases y with ⟨j, b⟩
      obtain rfl : i = j := h1
      have h2 : a = b := (e i).injective (Subtype.ext hxy)
      rw [h2]
  have hsurj : Function.Surjective f := by
    intro w
    by_cases hw : IsLeaf T w
    · obtain ⟨i, hi, -⟩ := spine_leaf_unique h w hw
      refine ⟨.inr ⟨i, (e i).symm ⟨w, hi, hw⟩⟩, ?_⟩
      change ((e i) ((e i).symm ⟨w, hi, hw⟩)).1 = w
      rw [Equiv.apply_symm_apply]
    · obtain ⟨i, hi⟩ := (h.mem_range_iff w).2 hw
      exact ⟨.inl i, hi⟩
  have hadj : ∀ a b, T.Adj (f a) (f b) ↔ (Cat k l).Adj a b := by
    have hsl : ∀ i x, T.Adj (v i) (f (.inr x)) ↔ x.1 = i := by
      intro i x
      constructor
      · exact fun ha => (spine_leaf_unique h _ (hx x).2).unique (hx x).1 ha
      · rintro rfl
        exact (hx x).1
    rintro (i | x) (j | y)
    · exact (h.adj_iff i j).trans pathGraph_adj
    · exact hsl i y
    · exact (T.adj_comm _ _).trans (hsl j x)
    · refine iff_of_false ?_ (cat_leaf_leaf x y)
      intro ha
      have : f (.inr y) = v x.1 := (hx x).2 ha (hx x).1.symm
      exact hv x.1 (this ▸ (hx y).2)
  refine ⟨l, ?_, ?_, ⟨RelIso.symm ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, ?_⟩⟩⟩
  · rw [hl ⟨0, hk⟩]
    exact spine_end_hairy h _ (Or.inl rfl)
  · rw [hl ⟨k - 1, by omega⟩]
    exact spine_end_hairy h _ (Or.inr (Nat.sub_add_cancel hk))
  · intro a b
    exact hadj a b

end EveryCaterpillar
