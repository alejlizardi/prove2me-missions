import FMS1.Cycbp.Basic

/-!
# Support definition `evl.pd`: the graph `P^Δ` on `ℓ + 3` vertices

Vertices `Fin (ℓ + 3)`: `j ≤ ℓ` is `v_j`, `ℓ + 1` is `w_0`, `ℓ + 2` is `w_ℓ`.
The *index* `pidx ℓ x` is `j` for `v_j`, `0` for `w_0`, `ℓ` for `w_ℓ` (so `w_j = v_j` for `0 < j < ℓ`).
Edges: two distinct vertices are adjacent iff their indices differ by exactly one, or both have
index `0` (the edge `v_0 w_0`). This is the path `v_0 ⋯ v_ℓ`, plus `w_0` joined to `v_0, v_1`, plus
`w_ℓ` joined to `v_{ℓ-1}` (main.tex Fig. `fig_pathtriangle`; library survey def.p_delta §1).
`pdV ℓ = v_ℓ` and `pdW ℓ = w_ℓ` are the target pair.
-/

namespace Cycbp

/-- The index of a vertex of `P^Δ`: `v_j ↦ j`, `w_0 ↦ 0`, `w_ℓ ↦ ℓ`. -/
def pidx (ℓ : ℕ) (x : Fin (ℓ + 3)) : ℕ :=
  if x.val ≤ ℓ then x.val else if x.val = ℓ + 1 then 0 else ℓ

/-- The graph `P^Δ` on `Fin (ℓ + 3)`. -/
def PD (ℓ : ℕ) : SimpleGraph (Fin (ℓ + 3)) where
  Adj x y := x ≠ y ∧ (pidx ℓ x + 1 = pidx ℓ y ∨ pidx ℓ y + 1 = pidx ℓ x ∨
    (pidx ℓ x = 0 ∧ pidx ℓ y = 0))
  symm := ⟨fun x y h => ⟨h.1.symm, by omega⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- `v_ℓ`. -/
def pdV (ℓ : ℕ) : Fin (ℓ + 3) := ⟨ℓ, by omega⟩

/-- `w_ℓ`. -/
def pdW (ℓ : ℕ) : Fin (ℓ + 3) := ⟨ℓ + 2, by omega⟩

theorem pidx_pdV (ℓ : ℕ) : pidx ℓ (pdV ℓ) = ℓ := by simp [pidx, pdV]

theorem pidx_pdW (ℓ : ℕ) : pidx ℓ (pdW ℓ) = ℓ := by simp [pidx, pdW]

theorem pidx_le (ℓ : ℕ) (x : Fin (ℓ + 3)) : pidx ℓ x ≤ ℓ := by
  unfold pidx; split_ifs <;> omega

end Cycbp
