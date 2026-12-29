import EveryCaterpillar.Support.Process

/-!
# One round of the `T`-process, from an explicit copy of `T`, for an arbitrary graph `T`
-/

namespace EveryCaterpillar

open SimpleGraph

variable {V W : Type*} [Fintype V]

/-- An explicit copy of `T` in `G + xy` that uses the pair `xy` makes `x` and `y` adjacent after
one round. Here `xy` may already be an edge of `G`. -/
theorem hStep_adj_of_copy (T : SimpleGraph W) (G : SimpleGraph V) {x y : V} (f : W → V)
    (hf : Function.Injective f)
    (hadj : ∀ a b, T.Adj a b → G.Adj (f a) (f b) ∨ (f a = x ∧ f b = y) ∨ (f a = y ∧ f b = x))
    (he : ∃ a b, T.Adj a b ∧ f a = x ∧ f b = y) : (FMS1.hStep T G).Adj x y := by
  by_cases hG : G.Adj x y
  · exact le_hStep T G hG
  · refine (hStep_adj_iff T G ?_ hG).2 ⟨f, hf, hadj, he⟩
    obtain ⟨a, b, hab, rfl, rfl⟩ := he
    exact hf.ne hab.ne

/-- If a round changes `G`, the next graph contains a copy of `T`. -/
theorem exists_copy_of_hStep_ne (T : SimpleGraph W) (G : SimpleGraph V)
    (h : G ≠ FMS1.hStep T G) : ∃ f : W ↪ V, T.map f ≤ FMS1.hStep T G := by
  obtain ⟨x, y, hxy, hn⟩ : ∃ x y, (FMS1.hStep T G).Adj x y ∧ ¬ G.Adj x y := by
    by_contra hno
    push Not at hno
    exact h (le_antisymm (le_hStep T G) fun x y hxy => hno x y hxy)
  obtain ⟨f, hf, hadj, -⟩ := (hStep_adj_iff T G hxy.ne hn).1 hxy
  refine ⟨⟨f, hf⟩, (map_le_iff_le_comap _ _ _).2 fun a b hab => ?_⟩
  show (FMS1.hStep T G).Adj (f a) (f b)
  rcases hadj a b hab with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact le_hStep T G h
  · rw [h1, h2]; exact hxy
  · rw [h1, h2]; exact hxy.symm

end EveryCaterpillar
