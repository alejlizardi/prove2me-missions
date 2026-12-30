import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import NilpotentDirectedCycles.Proofs.LemSingleton
import NilpotentDirectedCycles.Support.CaseTwo
import NilpotentDirectedCycles.Support.LiftOfHam
import NilpotentDirectedCycles.Support.SylowFrattini

/-! Case II of the proof of Proposition 6: labels for the layers, and the Hamiltonian cycle of the
quotient which one label in each layer gives. -/

namespace NilpotentDirectedCycles

universe u

/-- A homomorphism from `V(K)` to `Z_p` that is trivial on `U_p(Γ)` is trivial on `U(Γ)`. -/
theorem hom_eq_one_of_gammaSpan {primes : Finset ℕ} {K : Type u} [Group K] [Finite K]
    [Group.IsNilpotent K] {m : ℕ} [NeZero m] {A : ZMod m → Set K} (d : RichData primes A)
    (Γ : Set (d.VecIndex × d.X)) {p : ℕ} [Fact p.Prime] (P : Sylow p K)
    (φ : FrattiniQuot K →* Multiplicative (ZMod p)) (h : ∀ v ∈ d.gammaSpanPart Γ P, φ v = 1)
    (v : FrattiniQuot K) (hv : v ∈ d.gammaSpan Γ) : φ v = 1 := by
  obtain ⟨N, hN1, hN2⟩ := exists_pow_proj P
  have heq : φ.comp (QuotientGroup.mk' (frattini K)) =
      (powMonoidHom N).comp (φ.comp (QuotientGroup.mk' (frattini K))) := by
    refine hom_eq_of_sylow Fact.out P _ _ fun x hx => ?_
    change φ (x : FrattiniQuot K) = φ (x : FrattiniQuot K) ^ N
    rw [← map_pow]
    exact congrArg φ (hN2 _ (Subgroup.mem_map_of_mem _ hx)).symm
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective v
  have h1 : φ (k : FrattiniQuot K) = φ (k : FrattiniQuot K) ^ N := DFunLike.congr_fun heq k
  rw [h1, ← map_pow]
  exact h _ ⟨pow_mem hv N, hN1 _⟩

/-- If a homomorphism from `V(K)` to `Z_p` is invariant under an automorphism on `V_p`, then it is
invariant on all of `V(K)`. -/
theorem hom_aut_eq {K : Type*} [Group K] [Finite K] {p : ℕ} (hp : p.Prime) (P : Sylow p K)
    (φ : FrattiniQuot K →* Multiplicative (ZMod p)) (a : MulAut (FrattiniQuot K))
    (h : ∀ v ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K)), φ (a v) = φ v)
    (v : FrattiniQuot K) : φ (a v) = φ v := by
  have heq : (φ.comp a.toMonoidHom).comp (QuotientGroup.mk' (frattini K)) =
      φ.comp (QuotientGroup.mk' (frattini K)) :=
    hom_eq_of_sylow hp P _ _ fun x hx => h _ (Subgroup.mem_map_of_mem _ hx)
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective v
  exact DFunLike.congr_fun heq k

/-- One label in every layer, the label `a_0` in the layers `n(j, x)`. -/
theorem exists_base_labels {primes : Finset ℕ} {K : Type u} [Group K] [Finite K]
    [Group.IsNilpotent K] {m : ℕ} [NeZero m] {A : ZMod m → Set K} (d : RichData primes A) :
    ∃ c : ZMod m → K, (∀ n, c n ∈ A n) ∧ ∀ j x, c (d.layer j x) = d.label j x 0 := by
  have h : ∀ n, ∃ a ∈ A n, ∀ j x, d.layer j x = n → a = d.label j x 0 := by
    intro n
    by_cases hn : ∃ j x, d.layer j x = n
    · obtain ⟨j, x, rfl⟩ := hn
      refine ⟨d.label j x 0, d.layer_eq j x ▸ Set.mem_range_self _, fun j' x' h' => ?_⟩
      have h2 : (j', x') = (j, x) := d.layer_injective h'
      cases h2
      rfl
    · obtain ⟨a, ha⟩ := d.nonempty n
      exact ⟨a, ha, fun j x h => absurd ⟨j, x, h⟩ hn⟩
  choose c hc hc' using h
  exact ⟨c, hc, fun j x => hc' _ j x rfl⟩

/-- For `e = (j, i)` replace the label `a_0` by `a_i` in the layers `(e, x)`, `x` in `T`. A
homomorphism `φ` from `V(K)` to an abelian group changes its value on the product of the labels by the
product of the `φ(x · v_e)`, `x` in `T`. -/
theorem exists_changed_labels {primes : Finset ℕ} {K : Type u} [Group K] [Finite K]
    [Group.IsNilpotent K] {m : ℕ} [NeZero m] {A : ZMod m → Set K} (d : RichData primes A)
    (c₀ : ZMod m → K) (hc₀ : ∀ n, c₀ n ∈ A n) (hc₀' : ∀ j x, c₀ (d.layer j x) = d.label j x 0)
    (e : d.VecIndex) (T : Finset d.X) :
    ∃ c : ZMod m → K, (∀ n, c n ∈ A n) ∧ (∀ j x, x ∉ T → c (d.layer j x) = d.label j x 0) ∧
      ∀ (p : ℕ) (φ : FrattiniQuot K →* Multiplicative (ZMod p)),
        ∏ n, φ (c n : FrattiniQuot K) =
          (∏ n, φ (c₀ n : FrattiniQuot K)) * ∏ x ∈ T, φ (d.act x (d.vec e.1 e.2)) := by
  classical
  have h : ∀ n, ∃ a ∈ A n, (∀ x ∈ T, d.layer e.1 x = n → a = d.label e.1 x e.2.succ) ∧
      ((∀ x ∈ T, d.layer e.1 x ≠ n) → a = c₀ n) := by
    intro n
    by_cases hn : ∃ x ∈ T, d.layer e.1 x = n
    · obtain ⟨x, hx, rfl⟩ := hn
      refine ⟨d.label e.1 x e.2.succ, d.layer_eq e.1 x ▸ Set.mem_range_self _, fun x' _ h' => ?_,
        fun h' => absurd rfl (h' x hx)⟩
      have h2 : (e.1, x') = (e.1, x) := d.layer_injective h'
      rw [(Prod.mk.inj h2).2]
    · exact ⟨c₀ n, hc₀ n, fun x hx h => absurd ⟨x, hx, h⟩ hn, fun _ => rfl⟩
  choose c hc hc1 hc2 using h
  refine ⟨c, hc, fun j x hx => ?_, fun p φ => ?_⟩
  · rw [hc2 _ fun x' hx' h' => ?_, hc₀']
    have h2 : (e.1, x') = (j, x) := d.layer_injective h'
    exact hx ((Prod.mk.inj h2).2 ▸ hx')
  · rw [mul_comm, ← div_eq_iff_eq_mul, ← Finset.prod_div_distrib]
    have hinj : Set.InjOn (d.layer e.1) (T : Set d.X) := fun x _ y _ hxy =>
      (Prod.mk.inj (d.layer_injective (a₁ := (e.1, x)) (a₂ := (e.1, y)) hxy)).2
    rw [← Finset.prod_subset (Finset.subset_univ (T.image (d.layer e.1))), Finset.prod_image hinj]
    · refine Finset.prod_congr rfl fun x hx => ?_
      rw [hc1 _ x hx rfl, hc₀', ← map_div, ← d.label_eq, div_eq_mul_inv]
      rfl
    · intro n _ hn
      rw [hc2 n fun x hx h => hn (Finset.mem_image.mpr ⟨x, hx, h⟩), div_self']

/-- The product over `0, …, m - 1` in this order, in an abelian group, is the product over `Z_m`. -/
theorem list_prod_eq_prod_zmod {M : Type*} [CommMonoid M] {m : ℕ} [NeZero m] (f : ZMod m → M) :
    ((List.range m).map fun i => f (i : ZMod m)).prod = ∏ n, f n := by
  have h : ((List.range m).map fun i => f (i : ZMod m)) =
      List.map (fun i : ℕ => f (i : ZMod m)) (List.range m) := by
    simp only [List.bind_eq_flatMap, List.pure_def, List.map_flatMap, List.map_cons, List.map_nil]
    exact List.flatMap_pure_eq_map _ _
  rw [h]
  change ∏ i ∈ Finset.range m, f (i : ZMod m) = _
  refine Finset.prod_bij' (fun i _ => (i : ZMod m)) (fun n _ => n.val) ?_ ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_univ _
  · intro n _; exact Finset.mem_range.mpr n.val_lt
  · intro i hi; exact ZMod.val_cast_of_lt (Finset.mem_range.mp hi)
  · intro n _; exact ZMod.natCast_zmod_val n
  · intro i _; rfl

/-- Let `K / H(Γ)` be cyclic and let `c` choose one label in every layer, the label `a_0` in the layers
with an element of `Γ`. If for every prime `p` dividing `|K / H(Γ)|` some homomorphism from `V(K)` to
`Z_p`, trivial on `H(Γ)`, is non-trivial on the product of the labels, then the label sets `C` that keep
`C(Γ)` in the layers with an element of `Γ` and the label `c` in the others are as Case II asks. -/
theorem exists_layers_of_labels {primes : Finset ℕ} {K : Type u} [Group K] [Finite K]
    [Group.IsNilpotent K] {m : ℕ} [NeZero m] {A : ZMod m → Set K} (d : RichData primes A)
    (Γ : Set (d.VecIndex × d.X)) [IsCyclic (K ⧸ d.gammaSubgroup Γ)]
    (c : ZMod m → K) (hc : ∀ n, c n ∈ A n)
    (hcΓ : ∀ (j : d.J) (i : Fin (d.r j)) (x : d.X), ((⟨j, i⟩ : d.VecIndex), x) ∈ Γ →
      c (d.layer j x) = d.label j x 0)
    (hφ : ∀ p ∈ (Nat.card (K ⧸ d.gammaSubgroup Γ)).primeFactors,
      ∃ φ : FrattiniQuot K →* Multiplicative (ZMod p),
        (∀ k ∈ d.gammaSubgroup Γ, φ (k : FrattiniQuot K) = 1) ∧
          ∏ n, φ (c n : FrattiniQuot K) ≠ 1) :
    ∃ C : ZMod m → Set K,
      Nonempty (LiftData A C (d.gammaSubgroup Γ)) ∧
      (∀ (j : d.J) (i : Fin (d.r j)) (x : d.X), ((⟨j, i⟩ : d.VecIndex), x) ∈ Γ →
        C (d.layer j x) = d.gammaLabels Γ j x ∧
          Reserved C (d.gammaSubgroup Γ) (d.layer j x)) ∧
      d.gammaSubgroup Γ = Subgroup.normalClosure
        (⋃ n ∈ {n | ∃ (j : d.J) (i : Fin (d.r j)) (x : d.X),
          ((⟨j, i⟩ : d.VecIndex), x) ∈ Γ ∧ n = d.layer j x}, layerDifferences C n) := by
  let C : ZMod m → Set K := fun n => {a | a = c n ∨ ∃ (j : d.J) (i : Fin (d.r j)) (x : d.X),
    ((⟨j, i⟩ : d.VecIndex), x) ∈ Γ ∧ d.layer j x = n ∧ a ∈ d.gammaLabels Γ j x}
  have hlab : ∀ j x, ∀ a ∈ d.gammaLabels Γ j x,
      (a : K ⧸ d.gammaSubgroup Γ) = (d.label j x 0 : K ⧸ d.gammaSubgroup Γ) := by
    rintro j x a (rfl | ⟨i, hi, rfl⟩)
    · rfl
    · have h : d.label j x i.succ * (d.label j x 0)⁻¹ ∈ d.gammaSubgroup Γ :=
        Subgroup.subset_normalClosure ⟨j, i, x, hi, rfl⟩
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        mul_inv_eq_one] at h
      exact h
  have hCc : ∀ n, ∀ a ∈ C n,
      (a : K ⧸ d.gammaSubgroup Γ) = (c n : K ⧸ d.gammaSubgroup Γ) := by
    rintro n a (rfl | ⟨j, i, x, hi, rfl, ha⟩)
    · rfl
    · rw [hcΓ j i x hi, hlab j x a ha]
  have hCA : ∀ n, C n ⊆ A n := by
    rintro n a (rfl | ⟨j, i, x, hi, rfl, ha⟩)
    · exact hc n
    · rw [d.layer_eq]
      rcases ha with rfl | ⟨i', -, rfl⟩ <;> exact Set.mem_range_self _
  have hCΓ : ∀ (j : d.J) (i : Fin (d.r j)) (x : d.X), ((⟨j, i⟩ : d.VecIndex), x) ∈ Γ →
      C (d.layer j x) = d.gammaLabels Γ j x := by
    intro j i x hi
    ext a
    constructor
    · rintro (rfl | ⟨j', i', x', hi', h', ha⟩)
      · exact Or.inl (hcΓ j i x hi)
      · have h2 : (j', x') = (j, x) := d.layer_injective h'
        cases h2
        exact ha
    · exact fun ha => Or.inr ⟨j, i, x, hi, rfl, ha⟩
  have hres : ∀ n, Reserved C (d.gammaSubgroup Γ) n := fun n a ha b hb =>
    (hCc n a ha).trans (hCc n b hb).symm
  refine ⟨C, ?_, fun j i x hi => ⟨hCΓ j i x hi, hres _⟩, ?_⟩
  · refine exists_liftData (fun n => ⟨c n, Or.inl rfl⟩) hCA _ ?_
    refine (lem_singleton _ (fun n => (c n : K ⧸ d.gammaSubgroup Γ)) fun n => ?_).mpr ?_
    · ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact hCc n a ha
      · rintro rfl
        exact ⟨c n, Or.inl rfl, rfl⟩
    · rw [← Subgroup.zpowers_eq_closure]
      refine zpowers_eq_top_of_hom _ fun p hp => ?_
      obtain ⟨φ, hφ1, hφ2⟩ := hφ p hp
      refine ⟨QuotientGroup.lift _ (φ.comp (QuotientGroup.mk' (frattini K))) hφ1, ?_⟩
      rw [map_list_prod, List.map_map]
      rw [← list_prod_eq_prod_zmod] at hφ2
      exact hφ2
  · apply le_antisymm
    · refine Subgroup.normalClosure_mono ?_
      rintro _ ⟨j, i, x, hi, rfl⟩
      refine Set.mem_biUnion (show d.layer j x ∈ _ from ⟨j, i, x, hi, rfl⟩) ?_
      refine ⟨_, ?_, _, ?_, rfl⟩ <;> rw [hCΓ j i x hi]
      · exact Or.inr ⟨i, hi, rfl⟩
      · exact Or.inl rfl
    · refine Subgroup.normalClosure_le_normal ?_
      intro y hy
      simp only [Set.mem_iUnion] at hy
      obtain ⟨n, -, a, ha, b, hb, rfl⟩ := hy
      change a * b⁻¹ ∈ d.gammaSubgroup Γ
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hres n a ha b hb,
        mul_inv_cancel]

end NilpotentDirectedCycles
