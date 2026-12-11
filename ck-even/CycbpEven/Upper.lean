/-
# Arithmetic and a path lemma for the upper bound

* `two_cube_le_pow`: `2k³ ≤ (k-1)^j` for `k ≥ 8`, `j ≥ 4` (the hypothesis of the published FMS I
  long-walk lemma `FoldWalk.longwalk`; it fails at `k = 6`, which is why `SixWalk.lean` exists).
* `pow_le_two_Dbd`: `(k-1)^I ≤ 2 D_I`, and `Dbd_four_le`: `4(k-1)² + k + k/2 - 3 ≤ D_ρ + 1`.
* `exists_pathFn_of_runTime_pos`: a graph with positive running time contains a `k`-path.

Status: 0 `sorry`, 0 `axiom`.
-/
import CycbpEven.Extract
import FMS1.Cycbp.Upper
import FMS1.Support.Even.Upper.NonBip
import FMS1.Support.Even.Upper.BipPres

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem two_cube_le_pow {k : ℕ} (hk : 8 ≤ k) {j : ℕ} (hj : 4 ≤ j) : 2 * k ^ 3 ≤ (k - 1) ^ j := by
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 8 := ⟨k - 8, by omega⟩
  have h4 : 2 * (a + 8) ^ 3 ≤ (a + 8 - 1) ^ 4 := by
    rw [show a + 8 - 1 = a + 7 by omega]
    have : 2 * (a + 8) ^ 3 + (a ^ 4 + 26 * a ^ 3 + 246 * a ^ 2 + 988 * a + 1377) =
        (a + 7) ^ 4 := by ring
    omega
  exact le_trans h4 (Nat.pow_le_pow_right (by omega) hj)

/-- `(k-1)^I ≤ 2 · D_I`. -/
theorem pow_le_two_Dbd {k I : ℕ} (hk : 2 ≤ k) (hI : 2 ≤ I) : (k - 1) ^ I ≤ 2 * Dbd k I := by
  unfold Dbd
  obtain ⟨J, rfl⟩ : ∃ J, I = J + 2 := ⟨I - 2, by omega⟩
  have h1 : (k - 1) ^ 2 ≤ 2 * (((k - 1) ^ 2 + 4 * (k - 1) - 3) / 2) := by omega
  calc (k - 1) ^ (J + 2) = (k - 1) ^ J * (k - 1) ^ 2 := pow_add _ _ _
    _ ≤ (k - 1) ^ J * (2 * (((k - 1) ^ 2 + 4 * (k - 1) - 3) / 2)) := Nat.mul_le_mul_left _ h1
    _ = 2 * ((k - 1) ^ (J + 2 - 2) * (((k - 1) ^ 2 + 4 * (k - 1) - 3) / 2)) := by
      rw [show J + 2 - 2 = J by omega]
      ring

theorem exists_pathFn_of_runTime_pos {k : ℕ} {H : SimpleGraph V} (hpos : 0 < runTime k H) :
    ∃ (R : ℕ → V) (a b : V), IsPathFn H k R a b := by
  by_contra hno
  have hstable : proc k H 0 = proc k H (0 + 1) := by
    rw [proc_succ, proc_zero]
    ext a b
    constructor
    · exact fun h => Or.inl h
    · rintro (h | ⟨-, hp⟩)
      · exact h
      · obtain ⟨R, hR⟩ := hp.exists_isPathFn
        exact absurd ⟨R, a, b, hR⟩ hno
  have := runTime_le hstable
  omega

/-- `4(k-1)² + k + k/2 - 3 ≤ D_ρ + 1` for `k ≥ 8`, `ρ ≥ 4`. -/
theorem Dbd_four_le {k ρ : ℕ} (hk : 8 ≤ k) (hρ : 4 ≤ ρ) :
    4 * (k - 1) ^ 2 + k + k / 2 - 3 ≤ Dbd k ρ + 1 := by
  unfold Dbd
  obtain ⟨X, hX⟩ : ∃ X, X = (k - 1) ^ 2 := ⟨_, rfl⟩
  have hX7 : 7 * (k - 1) ≤ X := by
    rw [hX, pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have hpow : X ≤ (k - 1) ^ (ρ - 2) := by
    rw [hX]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  rw [← hX]
  have hD : 6 ≤ (X + 4 * (k - 1) - 3) / 2 := by omega
  have h1 : X * 6 ≤ (k - 1) ^ (ρ - 2) * ((X + 4 * (k - 1) - 3) / 2) := Nat.mul_le_mul hpow hD
  omega

end Cycbp
