import Definitions.Def_NilpotentDirectedCycles_FrattiniQuot
import Definitions.Def_NilpotentDirectedCycles_Layered
import Theorems.Thm_NilpotentDirectedCycles_lem_conn
import Mathlib.Logic.Relation
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.OrderOfElement

section

namespace NilpotentDirectedCycles

open scoped Pointwise

/-- The product set `A 0 * ⋯ * A (n - 1)` of the first `n` layers, indices read modulo `m`. -/
def layerProd {K : Type*} [Group K] {m : ℕ} (A : ZMod m → Set K) (n : ℕ) : Set K :=
  ((List.range n).map fun i => A (i : ZMod m)).prod

theorem layerProd_zero {K : Type*} [Group K] {m : ℕ} (A : ZMod m → Set K) :
    layerProd A 0 = 1 := by
  simp [layerProd]

theorem layerProd_succ {K : Type*} [Group K] {m : ℕ} (A : ZMod m → Set K) (n : ℕ) :
    layerProd A (n + 1) = layerProd A n * A (n : ZMod m) := by
  simp [layerProd, List.range_succ]

theorem layerProd_nonempty {K : Type*} [Group K] {m : ℕ} (A : ZMod m → Set K)
    (hA : ∀ i, (A i).Nonempty) (n : ℕ) : (layerProd A n).Nonempty := by
  induction n with
  | zero => rw [layerProd_zero]; exact Set.one_nonempty
  | succ n ih => rw [layerProd_succ]; exact ih.mul (hA _)

end NilpotentDirectedCycles

end

section

namespace NilpotentDirectedCycles

/-- For a finite nilpotent group `K` the quotient `V(K) = K / Φ(K)` is commutative. -/
theorem frattiniQuot_mul_comm {K : Type*} [Group K] [Finite K] [Group.IsNilpotent K]
    (a b : FrattiniQuot K) : a * b = b * a := by
  have hfact : ∀ p : (Nat.card K).primeFactors, Fact (p : ℕ).Prime :=
    fun p => ⟨Nat.prime_of_mem_primeFactors p.2⟩
  obtain ⟨e, -⟩ := frattiniQuot_decomp
    (fun p : (Nat.card K).primeFactors => (default : Sylow (p : ℕ) K))
  apply e.injective
  rw [map_mul, map_mul]
  funext p
  exact mul_comm (e a p) (e b p)

end NilpotentDirectedCycles

end

section

namespace NilpotentDirectedCycles

open scoped Pointwise

/-- In a commutative quotient, every difference of one of the first `n` layers is the image of a
difference of the product of these layers. -/
theorem layerProd_difference {K : Type*} [Group K] {N : Subgroup K} [N.Normal]
    (hc : ∀ a b : K ⧸ N, a * b = b * a) {m : ℕ} (A : ZMod m → Set K)
    (hA : ∀ i, (A i).Nonempty) (n : ℕ) : ∀ i < n, ∀ a ∈ A (i : ZMod m), ∀ b ∈ A (i : ZMod m),
      ∃ u ∈ layerProd A n, ∃ w ∈ layerProd A n, ((u * w⁻¹ : K) : K ⧸ N) = ((a * b⁻¹ : K) : K ⧸ N) := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi a ha b hb
    rw [layerProd_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
    · obtain ⟨u, hu, w, hw, h⟩ := ih i hlt a ha b hb
      obtain ⟨c, hcA⟩ := hA (n : ZMod m)
      refine ⟨u * c, Set.mul_mem_mul hu hcA, w * c, Set.mul_mem_mul hw hcA, ?_⟩
      rw [← h]
      congr 1
      group
    · obtain ⟨g, hg⟩ := layerProd_nonempty A hA i
      refine ⟨g * a, Set.mul_mem_mul hg ha, g * b, Set.mul_mem_mul hg hb, ?_⟩
      have h1 : g * a * (g * b)⁻¹ = g * (a * b⁻¹) * g⁻¹ := by group
      rw [h1, QuotientGroup.mk_mul, QuotientGroup.mk_mul, hc (g : K ⧸ N), mul_assoc,
        ← QuotientGroup.mk_mul, mul_inv_cancel, QuotientGroup.mk_one, mul_one]

end NilpotentDirectedCycles

end

section

open NilpotentDirectedCycles
open scoped Pointwise

theorem solution {K : Type*} [Group K] [Finite K] [Group.IsNilpotent K] {m : ℕ} [NeZero m]
    (A : ZMod m → Set K) (hA : ∀ i, (A i).Nonempty)
    (h : Subgroup.closure
      {v : FrattiniQuot K | ∃ i, ∃ d ∈ layerDifferences A i, v = (d : FrattiniQuot K)} = ⊤) :
    ∀ x y, Relation.ReflTransGen (layeredDigraph A).Adj x y := by
  rw [lem_conn A hA]
  change Subgroup.closure (layerProd A m) = ⊤
  apply frattini_nongenerating
  have hmap : (Subgroup.closure (layerProd A m)).map (QuotientGroup.mk' (frattini K)) = ⊤ := by
    rw [eq_top_iff, ← h, Subgroup.closure_le]
    rintro v ⟨i, d, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    have hi : ((i.val : ℕ) : ZMod m) = i := ZMod.natCast_zmod_val i
    obtain ⟨u, hu, w, hw, huw⟩ := layerProd_difference (N := frattini K) frattiniQuot_mul_comm A hA m
      i.val (ZMod.val_lt i) a (by rwa [hi]) b (by rwa [hi])
    exact ⟨u * w⁻¹, mul_mem (Subgroup.subset_closure hu)
      (inv_mem (Subgroup.subset_closure hw)), huw⟩
  have h2 := Subgroup.comap_map_eq (QuotientGroup.mk' (frattini K))
    (Subgroup.closure (layerProd A m))
  rw [hmap, Subgroup.comap_top, QuotientGroup.ker_mk'] at h2
  exact h2.symm

end
