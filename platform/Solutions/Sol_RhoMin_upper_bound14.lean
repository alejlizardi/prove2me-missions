import Definitions.Def_RhoMin_Defs
import Definitions.Def_RhoMin_Dir
import Definitions.Def_RhoMin_Piece
import Definitions.Def_RhoMin_Orient
import Definitions.Def_RhoMin_Gadget
import Definitions.Def_RhoMin_Every
import Definitions.Def_RhoMin_Split
import Theorems.Thm_RhoMin_every_n
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Inv

namespace RhoMin

variable {n : ℕ}

theorem rho_le (σ : Equiv.Perm (Fin n)) : rho σ ≤ n := Nat.findGreatest_le n
end RhoMin

open RhoMin

theorem solution {n : ℕ} (hn : 2 ≤ n) : ∃ σ : Equiv.Perm (Fin n), 2 ^ rho σ ≤ n ^ 14 := by
  by_cases h : n < 8
  · refine ⟨Equiv.refl _, ?_⟩
    calc 2 ^ rho (Equiv.refl (Fin n)) ≤ 2 ^ 14 :=
          Nat.pow_le_pow_right (by decide) (by have := rho_le (Equiv.refl (Fin n)); omega)
      _ ≤ n ^ 14 := Nat.pow_le_pow_left hn 14
  · obtain ⟨σ, hσ⟩ := every_n (n := n) (by omega)
    refine ⟨σ, ?_⟩
    calc 2 ^ rho σ ≤ 2 ^ (Nat.log 2 n * 14) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ Nat.log 2 n) ^ 14 := Nat.pow_mul _ _ _
      _ ≤ n ^ 14 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 14
