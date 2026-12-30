import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Relation
import NilpotentDirectedCycles.Defs.Layered

/-! Connectedness of `L(K; A)`. -/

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

/-- From `(0, k)` a directed walk leads to `(n, k * g)` for every `g` in the product of the first `n`
layers. -/
theorem reach_layerProd {K : Type*} [Group K] {m : ℕ} [NeZero m] (A : ZMod m → Set K)
    (k : K) (n : ℕ) : ∀ g ∈ layerProd A n,
      Relation.ReflTransGen (layeredDigraph A).Adj ((0 : ZMod m), k) ((n : ZMod m), k * g) := by
  induction n with
  | zero =>
    intro g hg
    rw [layerProd_zero, Set.mem_one] at hg
    subst hg
    simpa using Relation.ReflTransGen.refl
  | succ n ih =>
    intro g hg
    rw [layerProd_succ] at hg
    obtain ⟨u, hu, a, ha, rfl⟩ := Set.mem_mul.1 hg
    exact (ih u hu).tail ⟨by simp, a, ha, by simp [mul_assoc]⟩

/-- Every vertex reaches a vertex that lies `n` layers further. -/
theorem reach_forward {K : Type*} [Group K] {m : ℕ} [NeZero m] (A : ZMod m → Set K)
    (hA : ∀ i, (A i).Nonempty) (x : ZMod m × K) (n : ℕ) :
    ∃ k, Relation.ReflTransGen (layeredDigraph A).Adj x (x.1 + (n : ZMod m), k) := by
  induction n with
  | zero => exact ⟨x.2, by simpa using Relation.ReflTransGen.refl⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨a, ha⟩ := hA (x.1 + (n : ZMod m))
    exact ⟨k * a, hk.tail ⟨by simp [add_assoc], a, ha, rfl⟩⟩

/-- What is reached from `(0, 1)` lies in layer `n < m` with second entry in `⟨W⟩` times the product of
the first `n` layers. -/
theorem reach_invariant {K : Type*} [Group K] {m : ℕ} [NeZero m] (A : ZMod m → Set K)
    (y : ZMod m × K)
    (h : Relation.ReflTransGen (layeredDigraph A).Adj ((0 : ZMod m), (1 : K)) y) :
    ∃ n < m, y.1 = (n : ZMod m) ∧ ∃ u ∈ Subgroup.closure (layerProd A m), ∃ g ∈ layerProd A n,
      y.2 = u * g := by
  induction h with
  | refl =>
    exact ⟨0, Nat.pos_of_ne_zero (NeZero.ne m), by simp, 1, one_mem _, 1,
      by rw [layerProd_zero]; exact Set.one_mem_one, by simp⟩
  | tail _ hab ih =>
    obtain ⟨n, hn, h1, u, hu, g, hg, h2⟩ := ih
    obtain ⟨h3, a, ha, h4⟩ := hab
    rw [h1] at ha h3
    have hga : g * a ∈ layerProd A (n + 1) := by
      rw [layerProd_succ]; exact Set.mul_mem_mul hg ha
    rcases Nat.lt_or_ge (n + 1) m with hlt | hge
    · exact ⟨n + 1, hlt, by rw [h3]; simp, u, hu, g * a, hga, by rw [h4, h2, mul_assoc]⟩
    · have hm : n + 1 = m := by omega
      rw [hm] at hga
      refine ⟨0, by omega, ?_, u * (g * a), mul_mem hu (Subgroup.subset_closure hga), 1,
        by rw [layerProd_zero]; exact Set.one_mem_one, by rw [h4, h2]; simp [mul_assoc]⟩
      rw [h3, ← Nat.cast_succ, Nat.succ_eq_add_one, hm]; simp

/-- Let `K` be a finite group, `m ≥ 1` and `A 0, …, A (m - 1)` non-empty subsets of `K`. The layered
digraph `L(K; A)` is strongly connected (every vertex is reached from every vertex by a directed walk,
possibly of length 0) if and only if the product set `W = A 0 * A 1 * ⋯ * A (m - 1)`, in this order,
generates `K`. -/
theorem lem_conn {K : Type*} [Group K] [Finite K] {m : ℕ} [NeZero m] (A : ZMod m → Set K)
    (hA : ∀ i, (A i).Nonempty) :
    (∀ x y, Relation.ReflTransGen (layeredDigraph A).Adj x y) ↔
      Subgroup.closure ((List.range m).map fun i => A (i : ZMod m)).prod = ⊤ := by
  change _ ↔ Subgroup.closure (layerProd A m) = ⊤
  constructor
  · intro h
    rw [Subgroup.eq_top_iff']
    intro k
    obtain ⟨n, hn, h1, u, hu, g, hg, h2⟩ := reach_invariant A (0, k) (h _ _)
    have h0 : n = 0 := by
      have h3 : m ∣ n := (ZMod.natCast_eq_zero_iff n m).1 h1.symm
      exact Nat.eq_zero_of_dvd_of_lt h3 hn
    subst h0
    rw [layerProd_zero, Set.mem_one] at hg
    subst hg
    simp only [mul_one] at h2
    exact h2 ▸ hu
  · intro h x y
    have loop : ∀ g : K, ∀ k : K, Relation.ReflTransGen (layeredDigraph A).Adj
        ((0 : ZMod m), k) ((0 : ZMod m), k * g) := by
      intro g
      have hg : g ∈ Submonoid.closure (layerProd A m) := by
        rw [← Subgroup.closure_toSubmonoid_of_finite, h]; trivial
      induction hg using Submonoid.closure_induction with
      | mem g hg => intro k; simpa using reach_layerProd A k m g hg
      | one => intro k; simpa using Relation.ReflTransGen.refl
      | mul a b _ _ ha hb =>
        intro k
        rw [← mul_assoc]
        exact (ha k).trans (hb _)
    obtain ⟨k, hk⟩ := reach_forward A hA x (-x.1).val
    obtain ⟨g, hg⟩ := layerProd_nonempty A hA y.1.val
    have h2 := reach_layerProd A (y.2 * g⁻¹) y.1.val g hg
    have h3 := loop (k⁻¹ * (y.2 * g⁻¹)) k
    simp only [ZMod.natCast_val, ZMod.cast_id', id, add_neg_cancel] at hk
    simp only [ZMod.natCast_val, ZMod.cast_id', id, inv_mul_cancel_right] at h2
    rw [mul_inv_cancel_left] at h3
    exact (hk.trans h3).trans h2

end NilpotentDirectedCycles
