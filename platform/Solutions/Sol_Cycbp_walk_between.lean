import Definitions.Def_Cycbp_PathFn
import Theorems.Thm_Cycbp_exists_walk_fn

open Cycbp
open SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- A walk along `f` from `f i` to `f j` (either order), all of whose vertices are values `f t`,
`t < n`. -/
theorem solution {n : ℕ} {f : ℕ → V} {a b : V} (hf : IsPathFn G n f a b) {i j : ℕ}
    (hi : i < n) (hj : j < n) : ∃ w : G.Walk (f i) (f j), ∀ z ∈ w.support, ∃ t, t < n ∧ f t = z := by
  rcases le_total i j with h | h
  · obtain ⟨w, hw⟩ := exists_walk_fn (G := G) f (j - i) i (fun t ht => hf.adj (i + t) (by omega))
    refine ⟨w.copy rfl (by congr 1; omega), fun z hz => ?_⟩
    rw [Walk.support_copy, hw, List.mem_map] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rw [List.mem_range] at ht
    exact ⟨i + t, by omega, rfl⟩
  · obtain ⟨w, hw⟩ := exists_walk_fn (G := G) f (i - j) j (fun t ht => hf.adj (j + t) (by omega))
    refine ⟨(w.copy rfl (by congr 1; omega)).reverse, fun z hz => ?_⟩
    rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy, hw, List.mem_map] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rw [List.mem_range] at ht
    exact ⟨j + t, by omega, rfl⟩
