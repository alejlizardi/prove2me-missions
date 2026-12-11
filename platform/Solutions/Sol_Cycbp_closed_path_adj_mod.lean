import Definitions.Def_Cycbp_PathFn
import Theorems.Thm_Cycbp_closed_path_adj_mod_aux

open Cycbp
universe u

theorem solution {V : Type u} {G : SimpleGraph V} {k m : ℕ} (hk : 4 ≤ k)
    (hcl : ∀ x y, x ≠ y → HasKPath G k x y → G.Adj x y) {f : ℕ → V} {x y : V}
    (hf : IsPathFn G (m + 1) f x y) (hm : m % (k - 2) = 1) : G.Adj x y :=
  closed_path_adj_mod_aux hk hcl m f x y hf hm
