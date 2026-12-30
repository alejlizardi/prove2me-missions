import Definitions.Def_NilpotentDirectedCycles_FrattiniQuot
import Definitions.Def_NilpotentDirectedCycles_Layered
import Definitions.Def_NilpotentDirectedCycles_Lift
import Definitions.Def_NilpotentDirectedCycles_Reserved
import Definitions.Def_NilpotentDirectedCycles_Rich
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow

namespace NilpotentDirectedCycles

universe u

theorem lem_P {primes : Finset ℕ} {K : Type u} [Group K] [Finite K] [Group.IsNilpotent K]
    (hK : (Nat.card K).primeFactors ⊆ primes)
    {m : ℕ} [NeZero m] {A C : ZMod m → Set K} {H : Subgroup K} [H.Normal] (d : LiftData A C H)
    (hne : H ≠ ⊤) (J : Set (ZMod m)) (hJ : J.Nonempty) (hres : ∀ j ∈ J, Reserved C H j)
    (hH : H = Subgroup.normalClosure (⋃ j ∈ J, layerDifferences C j))
    (r : J → ℕ) (c : (j : J) → Fin (r j + 1) → K) (hc : ∀ j : J, C j = Set.range (c j)) :
    ∃ (R : RichData primes d.liftLabels) (e : R.X ≃* K ⧸ H) (f : R.J ≃ J)
      (hr : ∀ j, R.r j = r (f j)),
      (∀ (x : R.X) (k : K) (h h' : H), (k : K ⧸ H) = e x → (h' : K) = k * h * k⁻¹ →
        R.act x (h : FrattiniQuot H) = (h' : FrattiniQuot H)) ∧
      (∀ j x, d.IsCopy (f j) (e x) (R.layer j x)) ∧
      (∀ j (i : Fin (R.r j)), ∃ h : H,
        (h : K) = c (f j) (Fin.cast (hr j) i).succ * (c (f j) 0)⁻¹ ∧
          R.vec j i = (h : FrattiniQuot H)) := by sorry

end NilpotentDirectedCycles
