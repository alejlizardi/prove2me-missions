import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.TFAE

namespace NilpotentDirectedCycles

open scoped Pointwise

theorem lem_coset {G : Type*} [Group G] [Finite G] [Nontrivial G] [Group.IsNilpotent G]
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → (Nat.card G).primeFactors.card < p)
    (T : Set G) (hT : Subgroup.closure T = ⊤) :
    List.TFAE [
      ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧ ∃ g : G, T ⊆ g • (N : Set G),
      Subgroup.normalClosure {d : G | ∃ a ∈ T, ∃ b ∈ T, d = a * b⁻¹} ≠ ⊤,
      ∃ p : ℕ, p.Prime ∧ ∃ f : G →* Multiplicative (ZMod p),
        ∀ s ∈ T, f s = Multiplicative.ofAdd 1] := by sorry

end NilpotentDirectedCycles
