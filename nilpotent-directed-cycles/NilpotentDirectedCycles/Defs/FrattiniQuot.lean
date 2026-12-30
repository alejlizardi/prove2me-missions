import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow

/-! The Frattini quotients `V(K) = K / Φ(K)` and `V_p(K) = K_p / Φ(K_p)`, and the
decomposition of `V(K)` as the direct sum of the `V_p(K)` for a finite nilpotent group `K`. -/

namespace NilpotentDirectedCycles

/-- `V(K) = K / Φ(K)`, where `Φ(K)` is the Frattini subgroup of the group `K`. -/
abbrev FrattiniQuot (K : Type*) [Group K] : Type _ := K ⧸ frattini K

/-- `V_p(K) = K_p / Φ(K_p)`, where `K_p` is the Sylow `p`-subgroup `P` of `K`. A finite nilpotent group
has exactly one Sylow `p`-subgroup for each prime `p`; in general the quotient depends on `P`. -/
abbrev SylowFrattiniQuot {p : ℕ} {K : Type*} [Group K] (P : Sylow p K) : Type _ :=
  FrattiniQuot (P : Subgroup K)

section Elementary

variable {p : ℕ} [Fact p.Prime] {Q : Type*} [Group Q] [Finite Q]

/-- A maximal subgroup of a finite `p`-group contains all commutators and all `p`-th powers. -/
theorem mem_coatom_of_isPGroup (hQ : IsPGroup p Q) {M : Subgroup Q} (hM : IsCoatom M) (x y : Q) :
    x * y * x⁻¹ * y⁻¹ ∈ M ∧ x ^ p ∈ M := by
  have hnil : Group.IsNilpotent Q := hQ.isNilpotent
  have hN : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hM
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hQ
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hQ.to_subgroup M)
  have hlt : k < n := by
    have h1 : Nat.card M < Nat.card Q := by
      refine lt_of_le_of_ne (Subgroup.card_le_card_group M) fun h => hM.1 ?_
      exact Subgroup.eq_top_of_card_eq M h
    rw [hn, hk] at h1
    exact (Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mp h1
  obtain ⟨L, hL, hML⟩ := Sylow.exists_subgroup_card_pow_succ (p := p) (n := k)
    (by rw [hn]; exact pow_dvd_pow p hlt) hk
  have hLtop : L = ⊤ := hM.2 L (lt_of_le_of_ne hML (by
    rintro rfl
    rw [hk] at hL
    exact absurd (Nat.pow_right_injective (Fact.out : p.Prime).two_le hL) (by omega)))
  have hcard : Nat.card (Q ⧸ M) = p := by
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup M
    have h3 : Nat.card Q = p ^ (k + 1) := by rw [← hL, hLtop, Subgroup.card_top]
    rw [h3, hk, pow_succ, mul_comm] at h2
    exact (Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos k) h2).symm
  have hcyc : IsCyclic (Q ⧸ M) := isCyclic_of_prime_card hcard
  constructor
  · rw [← QuotientGroup.eq_one_iff]
    have hc : (x : Q ⧸ M) * y = y * x := by
      obtain ⟨g, hg⟩ := hcyc.exists_generator
      obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp (hg (x : Q ⧸ M))
      obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp (hg (y : Q ⧸ M))
      rw [← ha, ← hb, ← zpow_add, ← zpow_add, add_comm]
    change (x : Q ⧸ M) * y * (x : Q ⧸ M)⁻¹ * (y : Q ⧸ M)⁻¹ = 1
    rw [hc]
    group
  · rw [← QuotientGroup.eq_one_iff]
    change (x : Q ⧸ M) ^ p = 1
    rw [← hcard]
    exact pow_card_eq_one'

/-- The Frattini subgroup of a finite `p`-group contains all commutators and all `p`-th powers. -/
theorem mem_frattini_of_isPGroup (hQ : IsPGroup p Q) (x y : Q) :
    x * y * x⁻¹ * y⁻¹ ∈ frattini Q ∧ x ^ p ∈ frattini Q := by
  simp only [frattini, Order.radical, Subgroup.mem_iInf]
  exact ⟨fun M hM => (mem_coatom_of_isPGroup hQ hM x y).1,
    fun M hM => (mem_coatom_of_isPGroup hQ hM x y).2⟩

end Elementary

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Group K] [Finite K]

/-- `V_p(K)` is commutative. -/
instance (P : Sylow p K) : CommGroup (SylowFrattiniQuot P) :=
  { (inferInstance : Group (SylowFrattiniQuot P)) with
    mul_comm := by
      intro a b
      induction a using QuotientGroup.induction_on with | _ x
      induction b using QuotientGroup.induction_on with | _ y
      have h := (QuotientGroup.eq_one_iff _).mpr (mem_frattini_of_isPGroup P.2 x y).1
      change (x : SylowFrattiniQuot P) * y * (x : SylowFrattiniQuot P)⁻¹ *
        (y : SylowFrattiniQuot P)⁻¹ = 1 at h
      exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h) }

/-- `V_p(K)`, written additively, is a vector space over the field `F_p`. -/
noncomputable instance (P : Sylow p K) : Module (ZMod p) (Additive (SylowFrattiniQuot P)) :=
  AddCommGroup.zmodModule fun v => by
    induction v using Additive.rec with | _ a
    induction a using QuotientGroup.induction_on with | _ x
    have h := (QuotientGroup.eq_one_iff _).mpr (mem_frattini_of_isPGroup P.2 x x).2
    rw [← ofMul_pow]
    exact congrArg Additive.ofMul (by simpa using h)

/-- The Frattini subgroup of a normal subgroup lies in the Frattini subgroup of the group. -/
theorem map_frattini_le {K : Type*} [Group K] [Finite K] (N : Subgroup K) [N.Normal] :
    (frattini N).map N.subtype ≤ frattini K := by
  have hF : ((frattini N).map N.subtype).Normal := ConjAct.normal_of_characteristic_of_normal
  refine le_iInf₂ fun M hM => ?_
  by_contra hle
  have htop : M ⊔ (frattini N).map N.subtype = ⊤ :=
    hM.2 _ (lt_of_le_of_ne le_sup_left fun h => hle (h ▸ le_sup_right))
  have h1 : M.subgroupOf N ⊔ frattini N = ⊤ := by
    refine eq_top_iff.mpr fun n _ => ?_
    have hn : (n : K) ∈ M ⊔ (frattini N).map N.subtype := by rw [htop]; trivial
    obtain ⟨m, hm, f, hf, hmf⟩ := Subgroup.mem_sup_of_normal_right.mp hn
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hf
    have h2 : n * g⁻¹ ∈ M.subgroupOf N := by
      rw [Subgroup.mem_subgroupOf]
      have : ((n * g⁻¹ : N) : K) = m := by
        push_cast
        rw [← hmf]; simp
      rwa [this]
    have h3 := mul_mem (Subgroup.mem_sup_left (T := frattini N) h2)
      (Subgroup.mem_sup_right (S := M.subgroupOf N) hg)
    simpa using h3
  have h2 := Subgroup.subgroupOf_eq_top.mp (frattini_nongenerating h1)
  exact hle ((Subgroup.map_subtype_le (frattini N)).trans h2)

/-- `V(K)` is the direct sum of the `V_p(K)`: for a finite nilpotent group `K` with its Sylow subgroups
`P p`, `p` a prime divisor of `|K|`, there is an isomorphism from `K / Φ(K)` onto the product of the
`P p / Φ(P p)` that sends the class of an element `x` of `P p` to the class of `x` at `p` and `1` at the
other primes. -/
theorem frattiniQuot_decomp {K : Type*} [Group K] [Finite K] [Group.IsNilpotent K]
    (P : ∀ p : (Nat.card K).primeFactors, Sylow p K) :
    ∃ e : FrattiniQuot K ≃* (∀ p, SylowFrattiniQuot (P p)),
      ∀ p (x : (P p : Subgroup K)),
        e ((x : K) : FrattiniQuot K) = Pi.mulSingle p (x : SylowFrattiniQuot (P p)) := by
  classical
  have := Fintype.ofFinite K
  have hfact : ∀ p : (Nat.card K).primeFactors, Fact (p : ℕ).Prime :=
    fun p => ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have hnorm : ∀ p, (P p : Subgroup K).Normal := fun p =>
    (Group.isNilpotent_of_finite_tfae (G := K).out 0 3 rfl rfl).mp ‹_› p (hfact p) (P p)
  have hcomm : Pairwise fun p q => ∀ x y : K, x ∈ (P p : Subgroup K) → y ∈ (P q : Subgroup K) →
      Commute x y := by
    intro p q hne
    exact Subgroup.commute_of_normal_of_disjoint _ _ (hnorm p) (hnorm q)
      (IsPGroup.disjoint_of_ne p q (fun h => hne (Subtype.ext h)) _ _ (P p).2 (P q).2)
  let E₀ := Subgroup.noncommPiCoprod hcomm
  have hbij : Function.Bijective E₀ := by
    have : ∀ p, Fintype (P p) := fun p => Fintype.ofFinite (P p)
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · apply Subgroup.injective_noncommPiCoprod_of_iSupIndep
      apply Subgroup.independent_of_coprime_order hcomm
      intro p q hne
      have hne' : (p : ℕ) ≠ q := fun h => hne (Subtype.ext h)
      simp only [← Nat.card_eq_fintype_card]
      exact IsPGroup.coprime_card_of_ne p q hne' _ _ (P p).isPGroup' (P q).isPGroup'
    · simp only [← Nat.card_eq_fintype_card]
      calc
        Nat.card (∀ p, P p) = ∏ p, Nat.card (P p) := Nat.card_pi
        _ = ∏ p : (Nat.card K).primeFactors, p.1 ^ (Nat.card K).factorization p.1 :=
          Finset.prod_congr rfl fun p _ => (P p).card_eq_multiplicity
        _ = ∏ p ∈ (Nat.card K).primeFactors, p ^ (Nat.card K).factorization p :=
          Finset.prod_finset_coe (fun p => p ^ (Nat.card K).factorization p) _
        _ = (Nat.card K).factorization.prod (· ^ ·) := rfl
        _ = Nat.card K := Nat.prod_factorization_pow_eq_self Nat.card_pos.ne'
  let E : (∀ p, (P p : Subgroup K)) ≃* K := MulEquiv.ofBijective E₀ hbij
  let ψ : ∀ p, K →* SylowFrattiniQuot (P p) := fun p =>
    (QuotientGroup.mk' (frattini (P p : Subgroup K))).comp
      ((Pi.evalMonoidHom (fun p => (P p : Subgroup K)) p).comp E.symm.toMonoidHom)
  let θ : K →* (∀ p, SylowFrattiniQuot (P p)) := Pi.monoidHom ψ
  have hθ : ∀ y p, θ (E y) p = (y p : SylowFrattiniQuot (P p)) := by
    intro y p
    change ((E.symm (E y) p : (P p : Subgroup K)) : SylowFrattiniQuot (P p)) = _
    rw [E.symm_apply_apply]
  have hsurj : Function.Surjective θ := by
    intro v
    choose y hy using fun p => QuotientGroup.mk_surjective (v p)
    exact ⟨E y, funext fun p => (hθ y p).trans (hy p)⟩
  have hker : θ.ker = frattini K := by
    apply le_antisymm
    · intro x hx
      obtain ⟨y, rfl⟩ := E.surjective x
      have hy : ∀ p, y p ∈ frattini (P p : Subgroup K) := fun p => by
        rw [← QuotientGroup.eq_one_iff, ← hθ y p, MonoidHom.mem_ker.mp hx]
        rfl
      change Subgroup.noncommPiCoprod hcomm y ∈ frattini K
      rw [Subgroup.noncommPiCoprod_apply]
      refine Subgroup.noncommProd_mem _ _ fun p _ => ?_
      have := hnorm p
      exact map_frattini_le (P p : Subgroup K) (Subgroup.mem_map_of_mem _ (hy p))
    · intro x hx
      refine MonoidHom.mem_ker.mpr (funext fun p => ?_)
      have hs : Function.Surjective
          ((Pi.evalMonoidHom (fun p => (P p : Subgroup K)) p).comp E.symm.toMonoidHom) :=
        (Function.surjective_eval p).comp E.symm.surjective
      exact (QuotientGroup.eq_one_iff _).mpr (frattini_le_comap_frattini_of_surjective hs hx)
  refine ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective θ hsurj), fun p x => ?_⟩
  change θ (x : K) = _
  have hx : E (Pi.mulSingle p x) = (x : K) :=
    Subgroup.noncommPiCoprod_mulSingle (H := fun p => (P p : Subgroup K)) (hcomm := hcomm) p x
  rw [← hx]
  funext q
  rw [hθ]
  by_cases h : q = p
  · subst h; simp
  · simp [Pi.mulSingle_eq_of_ne h]

end NilpotentDirectedCycles
