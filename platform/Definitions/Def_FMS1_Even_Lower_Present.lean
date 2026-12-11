import Definitions.Def_Cycbp_PathFn
import Definitions.Def_FMS1_Even_Lower_PD

/-!
# Support `evl.present`: `v_ℓ w_ℓ` is an edge of the final graph of `P^Δ` (`ℓ ≥ k²`)

The final graph `F = proc k (PD ℓ) (runTime k (PD ℓ))` is closed (`proc_runTime_stable`) and
contains `P^Δ` (`proc_mono`). By `closed_path_adj_odd`: `v_ℓ ~ u` with `u = v_0` (ℓ odd; path
`v_ℓ … v_0`) or `u = w_0` (ℓ even; path `v_ℓ … v_1 v_0 w_0`); then the odd path
`w_ℓ v_{ℓ−1} … v_1 w_0 v_ℓ` (ℓ even) or `w_ℓ v_{ℓ−1} … v_1 w_0 v_0 v_ℓ` (ℓ odd) in `F` gives
`v_ℓ ~ w_ℓ`. Replaces the paper's appeal to Theorem 4.2(iii).
-/

namespace Cycbp

/-- The vertex with value `min a (ℓ+2)`. -/
def pdMk (ℓ a : ℕ) : Fin (ℓ + 3) := ⟨min a (ℓ + 2), by omega⟩

/-- `pidx` on raw values. -/
def pdPi (ℓ a : ℕ) : ℕ := if a ≤ ℓ then a else if a ≤ ℓ + 1 then 0 else ℓ

/-- First path: `v_ℓ, v_{ℓ-1}, …, v_0, w_0`. -/
def gA (ℓ t : ℕ) : ℕ := if t ≤ ℓ then ℓ - t else ℓ + 1

/-- Second path, `ℓ` even: `w_ℓ, v_{ℓ-1}, …, v_1, w_0, v_ℓ`. -/
def gBe (ℓ t : ℕ) : ℕ := if t = 0 then ℓ + 2 else if t < ℓ then ℓ - t else if t = ℓ then ℓ + 1 else ℓ

/-- Second path, `ℓ` odd: `w_ℓ, v_{ℓ-1}, …, v_1, w_0, v_0, v_ℓ`. -/
def gBo (ℓ t : ℕ) : ℕ :=
  if t = 0 then ℓ + 2 else if t < ℓ then ℓ - t else if t = ℓ then ℓ + 1 else if t = ℓ + 1 then 0
  else ℓ

end Cycbp
