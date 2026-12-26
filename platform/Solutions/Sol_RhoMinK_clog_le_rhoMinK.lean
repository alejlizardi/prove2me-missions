import Definitions.Def_RhoMinK_Basic
import Theorems.Thm_RhoMinK_add_one_le_two_pow_rhoMinK
import Mathlib.Data.Nat.Log

open RhoMinK in
theorem solution (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    Nat.clog 2 (n + 1) ≤ rhoMinK k n :=
  Nat.clog_le_of_le_pow (add_one_le_two_pow_rhoMinK k n hk hn)
