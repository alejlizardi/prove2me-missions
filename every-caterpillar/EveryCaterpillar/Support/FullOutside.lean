import EveryCaterpillar.Support.Copy

/-!
# Outside vertices of full degree, and frames in the process
-/

namespace EveryCaterpillar

open SimpleGraph

variable {V W : Type*}

/-- An outside vertex of full degree keeps full degree when edges are added. -/
theorem IsFullOutside.mono {U : Finset W} {φ : W → V} {G G' : SimpleGraph V} {z : V}
    (h : IsFullOutside U φ G z) (hG : G ≤ G') : IsFullOutside U φ G' z :=
  ⟨h.1, fun w hw => hG (h.2 w hw)⟩

/-- A framed graph is complete once `φ(U)` is a clique and every two different outside vertices are
adjacent. -/
theorem IsFrame.eq_top {T : SimpleGraph W} {U : Finset W} {φ : W → V} {G : SimpleGraph V}
    (h : IsFrame T U φ G) (h1 : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → G.Adj (φ a) (φ b))
    (h2 : ∀ v w, v ∉ φ '' (U : Set W) → w ∉ φ '' (U : Set W) → v ≠ w → G.Adj v w) : G = ⊤ := by
  refine top_le_iff.1 fun v w hvw => ?_
  have hne : v ≠ w := hvw.ne
  by_cases hv : v ∈ φ '' (U : Set W) <;> by_cases hw : w ∈ φ '' (U : Set W)
  · obtain ⟨a, ha, rfl⟩ := hv
    obtain ⟨b, hb, rfl⟩ := hw
    exact h1 a ha b hb fun e => hne (by rw [e])
  · obtain ⟨a, ha, rfl⟩ := hv
    exact h.outer a ha w hw
  · obtain ⟨b, hb, rfl⟩ := hw
    exact (h.outer b hb v hv).symm
  · exact h2 v w hv hw hne

end EveryCaterpillar
