import Definitions.Def_Cycbp_Extract
import Definitions.Def_Cycbp_Far
import Definitions.Def_FMS1_Even_RE
import Definitions.Def_FMS1_Even_Upper_NonBip_RepSum
import Definitions.Def_FMS1_Even_Upper_NonBip_MidPath
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

open Cycbp

/-- For `n ≥ (k-1)^T` (with `T ≥ 2`), `T ≤ rE n k`. -/
theorem solution {k n T : ℕ} (hk : 4 ≤ k) (hT : 2 ≤ T) (hn : (k - 1) ^ T ≤ n) :
    T ≤ rE n k := by
  have hb : 1 < k - 1 := by omega
  obtain ⟨S, rfl⟩ : ∃ S, T = S + 1 := ⟨T - 1, by omega⟩
  have hB : k - 1 ≤ (k - 1) ^ S := by
    calc k - 1 = (k - 1) ^ 1 := (pow_one _).symm
      _ ≤ (k - 1) ^ S := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow : (k - 1) ^ (S + 1) = (k - 1) ^ S * (k - 1) := pow_succ _ _
  have h3 : 3 * (k - 1) ^ S ≤ n := by
    have : (k - 1) ^ S * 3 ≤ (k - 1) ^ S * (k - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hk2 : 4 * k ≤ k ^ 2 := by nlinarith
  have hlt : (k - 1) ^ S < 2 * n + k ^ 2 - 5 * k := by omega
  have := (Nat.lt_clog_iff_pow_lt hb).mpr hlt
  unfold rE
  omega
