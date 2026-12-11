import Definitions.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- A path walk gives a path function, with values in its support. -/
theorem pathFn_of_walk {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    IsPathFn G (p.length + 1) (fun i => p.getVert i) a b ∧ ∀ i, p.getVert i ∈ p.support := by
  refine ⟨⟨by omega, p.getVert_zero, ?_, ?_, ?_⟩, fun i => p.getVert_mem_support i⟩
  · simp only [Nat.add_sub_cancel]; exact p.getVert_length
  · intro i hi
    exact p.adj_getVert_succ (by omega)
  · intro i j hi hj e
    rw [p.getVert_eq_support_getElem (by omega), p.getVert_eq_support_getElem (by omega)] at e
    exact (hp.support_nodup.getElem_inj_iff).mp e

variable [DecidableEq V]

end Cycbp

open Cycbp
open SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V}
variable [DecidableEq V]

/-- **Landing paths.** If a walk from `z` to a vertex of `W` stays inside `M`, then there is a path
`z = a_0, …, a_ℓ` ending on `W` whose vertices `a_0, …, a_{ℓ-1}` lie in `M \ W`; in particular
`ℓ ≤ |M \ W|`. -/
theorem solution (M W : Finset V) {z u : V} (hu : u ∈ W) (w : G.Walk z u)
    (hw : ∀ v ∈ w.support, v ∈ M) :
    ∃ (ℓ : ℕ) (a : ℕ → V) (u' : V), IsPathFn G (ℓ + 1) a z u' ∧ u' ∈ W ∧
      (∀ t, t < ℓ → a t ∈ M ∧ a t ∉ W) ∧ ℓ ≤ (M \ W).card := by
  classical
  let p := w.bypass
  have hp : p.IsPath := w.bypass_isPath
  have hsub : ∀ v ∈ p.support, v ∈ M := fun v hv => hw v (w.support_bypass_subset_support hv)
  obtain ⟨hf, hmem⟩ := pathFn_of_walk p hp
  have hex : ∃ i, p.getVert i ∈ W := ⟨p.length, by rw [p.getVert_length]; exact hu⟩
  let i := Nat.find hex
  have hi : p.getVert i ∈ W := Nat.find_spec hex
  have hmin : ∀ t, t < i → p.getVert t ∉ W := fun t ht => Nat.find_min hex ht
  have hil : i ≤ p.length := Nat.find_min' hex (by rw [p.getVert_length]; exact hu)
  have hoff : ∀ t, t < i → p.getVert t ∈ M ∧ p.getVert t ∉ W :=
    fun t ht => ⟨hsub _ (hmem t), hmin t ht⟩
  refine ⟨i, fun t => p.getVert t, p.getVert i,
    ⟨by omega, p.getVert_zero, by simp, fun t ht => hf.adj t (by omega),
      fun t₁ t₂ h₁ h₂ e => hf.inj t₁ t₂ (by omega) (by omega) e⟩, hi, hoff, ?_⟩
  have := Finset.card_le_card_of_injOn (fun t => p.getVert t) (s := Finset.range i) (t := M \ W)
    (fun t ht => by
      rw [Finset.coe_range, Set.mem_Iio] at ht
      obtain ⟨h1, h2⟩ := hoff t ht
      exact Finset.mem_sdiff.mpr ⟨h1, h2⟩)
    (fun t₁ h₁ t₂ h₂ e => by
      rw [Finset.coe_range, Set.mem_Iio] at h₁ h₂
      exact hf.inj t₁ t₂ (by omega) (by omega) e)
  simpa using this
