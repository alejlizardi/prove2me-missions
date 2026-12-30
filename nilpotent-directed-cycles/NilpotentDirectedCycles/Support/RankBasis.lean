import Mathlib.GroupTheory.Rank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import NilpotentDirectedCycles.Defs.FrattiniQuot

/-! The minimum number of generators of a finite nilpotent group is at most the largest dimension of
its spaces `V_p`, and a generating set of that size maps to a basis of some `V_p`. -/

namespace NilpotentDirectedCycles

/-- A surjective homomorphism onto a vector space over `F_p` maps generators to a spanning set. -/
theorem span_image_of_closure {p : ℕ} {G V : Type*} [Group G] [CommGroup V]
    [Module (ZMod p) (Additive V)] (φ : G →* V) (hφ : Function.Surjective φ) (T : Set G)
    (hT : Subgroup.closure T = ⊤) :
    ⊤ ≤ Submodule.span (ZMod p) (Set.range fun t : T => Additive.ofMul (φ t)) := by
  intro v _
  obtain ⟨g, hg⟩ := hφ v.toMul
  have hv : v = Additive.ofMul (φ g) := by rw [hg]; rfl
  rw [hv]
  have hmem : g ∈ Subgroup.closure T := by rw [hT]; trivial
  clear hv hg
  induction hmem using Subgroup.closure_induction with
  | mem x hx => exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  | one => rw [map_one]; exact Submodule.zero_mem _
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact Submodule.add_mem _ hx hy
  | inv x _ hx => rw [map_inv]; exact Submodule.neg_mem _ hx

/-- If a subgroup has elements over a spanning family of a vector space over `F_p`, it maps onto the
space. -/
theorem exists_mem_of_span {p : ℕ} {ι G V : Type*} [Group G] [CommGroup V]
    [Module (ZMod p) (Additive V)] (φ : G →* V) (S : Subgroup G) (v : ι → Additive V)
    (hv : Submodule.span (ZMod p) (Set.range v) = ⊤)
    (hS : ∀ i, ∃ s ∈ S, φ s = (v i).toMul) (x : V) : ∃ s ∈ S, φ s = x := by
  have h : Submodule.span (ZMod p) (Set.range v) ≤
      AddSubgroup.toZModSubmodule p (Subgroup.toAddSubgroup (S.map φ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hS i
  rw [hv] at h
  exact h (x := Additive.ofMul x) trivial

/-- A subgroup of a finite product of groups of pairwise different prime exponents that maps onto every
factor is the whole product. -/
theorem eq_top_of_forall_proj {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℕ)
    (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q) {V : ι → Type*} [∀ i, CommGroup (V i)]
    (hexp : ∀ i (x : V i), x ^ q i = 1) (S : Subgroup (∀ i, V i))
    (hS : ∀ i (x : V i), ∃ s ∈ S, s i = x) : S = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  rw [← Finset.univ_prod_mulSingle v]
  refine Subgroup.prod_mem _ fun i _ => ?_
  obtain ⟨s, hs, hsi⟩ := hS i (v i)
  have hc : Nat.Coprime (∏ j ∈ Finset.univ.erase i, q j) (q i) :=
    Nat.Coprime.prod_left fun j hj => (Nat.coprime_primes (hq j) (hq i)).mpr
      fun h => (Finset.mem_erase.mp hj).1 (hinj h)
  obtain ⟨m, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc (hq i).one_lt
  have h : Pi.mulSingle i (v i) = s ^ ((∏ j ∈ Finset.univ.erase i, q j) * m) := by
    funext j
    rw [Pi.pow_apply]
    by_cases hj : j = i
    · subst hj
      rw [Pi.mulSingle_eq_same, hsi, ← Nat.mod_add_div (_ * m) (q j), hm.2, pow_add, pow_mul, hexp]
      simp
    · rw [Pi.mulSingle_eq_of_ne hj]
      obtain ⟨c, hc⟩ := (Finset.dvd_prod_of_mem q
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).mul_right m
      rw [hc, pow_mul, hexp, one_pow]
  rw [h]
  exact S.pow_mem hs _

end NilpotentDirectedCycles
