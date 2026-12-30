import Mathlib.Logic.Relation
import NilpotentDirectedCycles.Defs.FrattiniQuot
import NilpotentDirectedCycles.Defs.Layered
import NilpotentDirectedCycles.Proofs.LemConn
import NilpotentDirectedCycles.Support.FrattiniComm

/-! Connectedness of `L(K; A)` from the differences of the layers. -/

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

/-- Let `K` be a finite nilpotent group, `m ≥ 1` and `A 0, …, A (m - 1)` non-empty subsets of `K`. If
the images in `V(K) = K / Φ(K)` of the differences `a * b⁻¹` (`a`, `b` in `A i`) of all layers `i`
together generate `V(K)`, then the layered digraph `L(K; A)` is strongly connected: every vertex is
reached from every vertex by a directed walk, possibly of length 0. -/
theorem lem_differences {K : Type*} [Group K] [Finite K] [Group.IsNilpotent K] {m : ℕ} [NeZero m]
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

end NilpotentDirectedCycles
