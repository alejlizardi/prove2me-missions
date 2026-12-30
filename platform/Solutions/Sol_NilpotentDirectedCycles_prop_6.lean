import Definitions.Def_NilpotentDirectedCycles_FrattiniQuot
import Definitions.Def_NilpotentDirectedCycles_Gamma
import Definitions.Def_NilpotentDirectedCycles_HamCycle
import Definitions.Def_NilpotentDirectedCycles_Layered
import Definitions.Def_NilpotentDirectedCycles_Lift
import Definitions.Def_NilpotentDirectedCycles_Reserved
import Definitions.Def_NilpotentDirectedCycles_Rich
import Theorems.Thm_NilpotentDirectedCycles_lem_1
import Theorems.Thm_NilpotentDirectedCycles_lem_P
import Theorems.Thm_NilpotentDirectedCycles_lem_differences
import Theorems.Thm_NilpotentDirectedCycles_lem_pgroup
import Theorems.Thm_NilpotentDirectedCycles_lem_singleton
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.GroupTheory.Rank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.Data.Set.Card
import Mathlib.Order.Minimal
import Mathlib.GroupTheory.SpecificGroups.ZGroup
import Mathlib.Order.Preorder.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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

/-- In a finite nilpotent group two elements of coprime orders commute. -/
theorem commute_of_coprime_orderOf {K : Type*} [Group K] [Finite K] [Group.IsNilpotent K] {a b : K}
    (h : (orderOf a).Coprime (orderOf b)) : Commute a b := by
  obtain ⟨e⟩ := ((Group.isNilpotent_of_finite_tfae (G := K)).out 0 4 rfl rfl).mp ‹_›
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  rw [MulEquiv.orderOf_eq, MulEquiv.orderOf_eq] at h
  refine Commute.map ?_ e.toMonoidHom
  funext q P
  have hq : Fact (q : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
  let π : (∀ p : (Nat.card K).primeFactors, ∀ P : Sylow p K, (P : Subgroup K)) →*
      (P : Subgroup K) :=
    { toFun := fun y => y q P, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hcop : (orderOf (π a)).Coprime (orderOf (π b)) :=
    Nat.Coprime.of_dvd (orderOf_map_dvd π a) (orderOf_map_dvd π b) h
  obtain ⟨i, hi⟩ := (IsPGroup.iff_orderOf.mp P.2) (π a)
  obtain ⟨j, hj⟩ := (IsPGroup.iff_orderOf.mp P.2) (π b)
  change π a * π b = π b * π a
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [orderOf_eq_one_iff.mp (hi.trans (pow_zero _)), one_mul, mul_one]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [orderOf_eq_one_iff.mp (hj.trans (pow_zero _)), one_mul, mul_one]
  rw [hi, hj, Nat.coprime_pow_left_iff hi0, Nat.coprime_pow_right_iff hj0, Nat.coprime_self] at hcop
  exact absurd hcop hq.out.one_lt.ne'

end NilpotentDirectedCycles

end

section

namespace NilpotentDirectedCycles

/-- There is an exponent `N` such that `w ↦ w ^ N` is the projection of `V(K)` onto its `p`-part. -/
theorem exists_primePart {K : Type*} [Group K] [Finite K] [Group.IsNilpotent K] (p : ℕ)
    [Fact p.Prime] : ∃ N : ℕ, ∀ P : Sylow p K,
      (∀ w : FrattiniQuot K, w ^ N ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K))) ∧
      ∀ v ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K)), v ^ N = v := by
  have hp : p.Prime := Fact.out
  obtain ⟨a, s, hs, hc⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := FrattiniQuot K)).ne' p hp.ne_one
  have hcop : (p ^ a).Coprime s := (hp.coprime_iff_not_dvd.mpr hs).pow_left a
  obtain ⟨N, hN1, hN0⟩ := Nat.chineseRemainder hcop 1 0
  refine ⟨N, fun P => ?_⟩
  let P' : Sylow p (FrattiniQuot K) :=
    P.mapSurjective (f := QuotientGroup.mk' (frattini K)) (QuotientGroup.mk'_surjective _)
  have hP' : (P' : Subgroup (FrattiniQuot K)) =
      (P : Subgroup K).map (QuotientGroup.mk' (frattini K)) := rfl
  have hnorm : (P' : Subgroup (FrattiniQuot K)).Normal :=
    (Group.isNilpotent_of_finite_tfae (G := FrattiniQuot K)).out 0 3 rfl rfl |>.mp inferInstance
      p ‹_› P'
  rw [← hP']
  constructor
  · intro w
    have h1 : (w ^ N) ^ p ^ a = 1 := by
      obtain ⟨c, rfl⟩ := (Nat.modEq_zero_iff_dvd).mp hN0
      rw [← pow_mul, show s * c * p ^ a = Nat.card (FrattiniQuot K) * c by rw [hc]; ring,
        pow_mul, pow_card_eq_one', one_pow]
    have h2 : IsPGroup p (Subgroup.zpowers (w ^ N)) := by
      obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one h1)
      exact IsPGroup.of_card (n := b) (by rw [Nat.card_zpowers, hb])
    obtain ⟨R, hR⟩ := h2.exists_le_sylow
    have hRP : R = P' := by
      have := Sylow.unique_of_normal P' hnorm
      exact Subsingleton.elim _ _
    exact hRP ▸ hR (Subgroup.mem_zpowers _)
  · intro v hv
    have h1 : Nat.card P' ∣ p ^ a := by
      obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp P'.2
      have h3 : (p ^ b).Coprime s := (hp.coprime_iff_not_dvd.mpr hs).pow_left b
      have h4 : p ^ b ∣ p ^ a * s := by
        rw [← hc]; exact hb ▸ Subgroup.card_subgroup_dvd_card _
      have h5 : Nat.card P' = p ^ b := hb
      rw [h5]
      exact h3.dvd_of_dvd_mul_right h4
    have h2 : orderOf v ∣ p ^ a := (Subgroup.orderOf_dvd_natCard _ hv).trans h1
    have h3 := (pow_eq_pow_iff_modEq (x := v)).mpr (hN1.of_dvd h2)
    rwa [pow_one] at h3

/-- `V_p(K)` has exponent `p`. -/
theorem primePart_pow {K : Type*} [Group K] [Finite K] [Group.IsNilpotent K] {p : ℕ}
    [Fact p.Prime] (P : Sylow p K) {v : FrattiniQuot K}
    (hv : v ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K))) : v ^ p = 1 := by
  obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hv
  have hn : (P : Subgroup K).Normal :=
    (Group.isNilpotent_of_finite_tfae (G := K)).out 0 3 rfl rfl |>.mp inferInstance p ‹_› P
  rw [← map_pow]
  refine (QuotientGroup.eq_one_iff _).mpr (map_frattini_le (P : Subgroup K) ?_)
  exact Subgroup.mem_map.mpr ⟨⟨k, hk⟩ ^ p, (mem_frattini_of_isPGroup P.2 ⟨k, hk⟩ 1).2, rfl⟩

/-- Let `U` and `e` generate the finite abelian group `W`, let the image of `w ↦ w ^ N` have exponent
`p` and not lie in `U`. Then there is a homomorphism `φ` to `F_p` with `φ(w) = 0` if and only if
`w ^ N ∈ U`, and `φ(e) ≠ 0`. -/
theorem exists_hyperplaneHom {W : Type*} [Group W] [Finite W] (hc : ∀ a b : W, a * b = b * a)
    {p : ℕ} [Fact p.Prime] {N : ℕ} {U : Subgroup W} {e : W} (hU : U ⊔ Subgroup.zpowers e = ⊤)
    (hN : ∀ w : W, (w ^ N) ^ p = 1) (hne : ∃ w : W, w ^ N ∉ U) :
    ∃ φ : W →* Multiplicative (ZMod p), (∀ w, φ w = 1 ↔ w ^ N ∈ U) ∧ φ e ≠ 1 := by
  letI : CommGroup W := { ‹Group W› with mul_comm := hc }
  let M : Subgroup W := U.comap (powMonoidHom N)
  have hM : ∀ w, w ∈ M ↔ w ^ N ∈ U := fun w => Iff.rfl
  have hUM : U ≤ M := fun u hu => (hM u).mpr (pow_mem hu N)
  have heM : e ∉ M := by
    intro he
    obtain ⟨w, hw⟩ := hne
    have h : (⊤ : Subgroup W) ≤ M := by
      rw [← hU]; exact sup_le hUM ((Subgroup.zpowers_le).mpr he)
    exact hw (h (Subgroup.mem_top w))
  have hgen : ∀ q : W ⧸ M, q ∈ Subgroup.zpowers (e : W ⧸ M) := by
    intro q
    induction q using QuotientGroup.induction_on with | _ w
    have hw : w ∈ U ⊔ Subgroup.zpowers e := hU ▸ Subgroup.mem_top w
    obtain ⟨u, hu, z, hz, rfl⟩ := Subgroup.mem_sup.mp hw
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff u).mpr (hUM hu), one_mul,
      QuotientGroup.mk_zpow]
  have hord : orderOf (e : W ⧸ M) = p := by
    refine orderOf_eq_prime ?_ (fun h => heM ((QuotientGroup.eq_one_iff e).mp h))
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hM, ← pow_mul, mul_comm, pow_mul, hN]
    exact one_mem U
  have hcard : Nat.card (W ⧸ M) = p := by
    rw [← hord, ← Nat.card_zpowers, (Subgroup.eq_top_iff' _).mpr hgen, Subgroup.card_top]
  let ε : W ⧸ M ≃* Multiplicative (ZMod p) :=
    mulEquivOfPrimeCardEq (p := p) hcard (by simp)
  have hφ : ∀ w, (ε.toMonoidHom.comp (QuotientGroup.mk' M)) w = 1 ↔ w ^ N ∈ U := by
    intro w
    rw [← hM, ← QuotientGroup.eq_one_iff]
    exact map_eq_one_iff ε ε.injective
  exact ⟨ε.toMonoidHom.comp (QuotientGroup.mk' M), hφ, fun h => heM ((hφ e).mp h)⟩

/-- An automorphism `a` of `p`-power order that preserves a subgroup `V` and the kernel of
`φ : V → F_p` acts trivially on the image: `φ(a v) = φ(v)`. -/
theorem hom_act_eq {W : Type*} [Group W] {p : ℕ} [Fact p.Prime]
    (φ : W →* Multiplicative (ZMod p)) (a : MulAut W) {k : ℕ} (ha : a ^ p ^ k = 1) (V : Subgroup W)
    (hV : ∀ v ∈ V, a v ∈ V) (hker : ∀ v ∈ V, φ v = 1 → φ (a v) = 1) :
    ∀ v ∈ V, φ (a v) = φ v := by
  by_cases h0 : ∀ v ∈ V, φ v = 1
  · intro v hv
    rw [h0 v hv, h0 _ (hV v hv)]
  push Not at h0
  obtain ⟨v₀, hv₀, hne⟩ := h0
  let f : W → ZMod p := fun w => (φ w).toAdd
  have hf0 : f v₀ ≠ 0 := fun h => hne (Multiplicative.toAdd.injective h)
  have hmul : ∀ v ∈ V, f (a v) = f (a v₀) / f v₀ * f v := by
    intro v hv
    let n : ℕ := (f v / f v₀).val
    have hn : (n : ZMod p) = f v / f v₀ := ZMod.natCast_zmod_val _
    have h1 : φ (v * (v₀ ^ n)⁻¹) = 1 := by
      apply Multiplicative.toAdd.injective
      rw [map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, toAdd_one, nsmul_eq_mul, hn]
      change f v + -(f v / f v₀ * f v₀) = 0
      field_simp
      ring
    have h2 := congrArg Multiplicative.toAdd
      (hker _ (mul_mem hv (inv_mem (pow_mem hv₀ n))) h1)
    rw [map_mul, map_inv, map_pow, map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow,
      toAdd_one, nsmul_eq_mul, hn] at h2
    change f (a v) + -(f v / f v₀ * f (a v₀)) = 0 at h2
    rw [add_neg_eq_zero.mp h2]
    ring
  let c := f (a v₀) / f v₀
  have hiter : ∀ n : ℕ, (a ^ n) v₀ ∈ V ∧ f ((a ^ n) v₀) = c ^ n * f v₀ := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using hv₀, by simp⟩
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply]
      exact ⟨hV _ ih.1, by rw [hmul _ ih.1, ih.2, pow_succ']; ring⟩
  have hc : c = 1 := by
    have h := (hiter (p ^ k)).2
    rw [ha, ZMod.pow_card_pow, MulAut.one_apply] at h
    exact (mul_right_cancel₀ hf0 ((one_mul _).trans h)).symm
  intro v hv
  apply Multiplicative.toAdd.injective
  change f (a v) = f v
  rw [hmul v hv]
  change c * f v = f v
  rw [hc, one_mul]

/-- An element of finite order is the product of one of `p`-power order and one of order prime
to `p`. -/
theorem exists_mul_primePart {X : Type*} [Group X] [Finite X] {p : ℕ} (hp : p.Prime) (y : X) :
    ∃ a b : X, y = a * b ∧ (∃ k, orderOf a = p ^ k) ∧ (orderOf b).Coprime p := by
  obtain ⟨k, s, hs, hc⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos y).ne' p hp.ne_one
  have hps : p.Coprime s := hp.coprime_iff_not_dvd.mpr hs
  have hcop : (p ^ k).Coprime s := hps.pow_left k
  obtain ⟨N, hN1, hN0⟩ := Nat.chineseRemainder hcop 1 0
  obtain ⟨M, hM0, hM1⟩ := Nat.chineseRemainder hcop 0 1
  refine ⟨y ^ N, y ^ M, ?_, ?_, ?_⟩
  · have h : 1 ≡ N + M [MOD orderOf y] := by
      rw [hc]
      exact ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        ⟨(hN1.add hM0), by simpa using hN0.add hM1⟩).symm
    rw [← pow_add]
    simpa using (pow_eq_pow_iff_modEq (x := y)).mpr h
  · have h : (y ^ N) ^ p ^ k = 1 := by
      obtain ⟨c, rfl⟩ := (Nat.modEq_zero_iff_dvd).mp hN0
      rw [← pow_mul, show s * c * p ^ k = orderOf y * c by rw [hc]; ring, pow_mul,
        pow_orderOf_eq_one, one_pow]
    obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one h)
    exact ⟨b, hb⟩
  · have h : (y ^ M) ^ s = 1 := by
      obtain ⟨c, rfl⟩ := (Nat.modEq_zero_iff_dvd).mp hM0
      rw [← pow_mul, show p ^ k * c * s = orderOf y * c by rw [hc]; ring, pow_mul,
        pow_orderOf_eq_one, one_pow]
    exact Nat.Coprime.of_dvd_left (orderOf_dvd_of_pow_eq_one h) hps.symm

end NilpotentDirectedCycles

end

section

namespace NilpotentDirectedCycles

/-- A Sylow subgroup of a finite nilpotent group is normal. -/
theorem sylow_normal {K : Type*} [Group K] [Finite K] [Group.IsNilpotent K] {p : ℕ} [Fact p.Prime]
    (P : Sylow p K) : (P : Subgroup K).Normal :=
  (Group.isNilpotent_of_finite_tfae (G := K).out 0 3 rfl rfl).mp ‹_› p ‹_› P

/-- An element of `p`-power order of a finite nilpotent group lies in the Sylow `p`-subgroup. -/
theorem mem_sylow_of_pow {K : Type*} [Group K] [Finite K] [Group.IsNilpotent K] {p : ℕ}
    [Fact p.Prime] (P : Sylow p K) {x : K} {a : ℕ} (hx : x ^ p ^ a = 1) : x ∈ (P : Subgroup K) := by
  have hZ : IsPGroup p (Subgroup.zpowers x) := by
    rintro ⟨_, k, rfl⟩
    refine ⟨a, Subtype.ext ?_⟩
    change (x ^ k) ^ p ^ a = 1
    rw [← zpow_natCast, zpow_comm, zpow_natCast, hx, one_zpow]
  obtain ⟨R, hR⟩ := hZ.exists_le_sylow
  have := Sylow.unique_of_normal P (sylow_normal P)
  have hRP : R = P := Subsingleton.elim _ _
  exact hRP ▸ hR (Subgroup.mem_zpowers x)

/-- If the Sylow `p`-subgroup of a finite nilpotent group `K` lies in `H Φ(K)`, it lies in `H`. -/
theorem sylow_le_of_le_sup_frattini {K : Type*} [Group K] [Finite K] [Group.IsNilpotent K] {p : ℕ}
    [Fact p.Prime] (P : Sylow p K) (H : Subgroup K) (h : (P : Subgroup K) ≤ H ⊔ frattini K) :
    (P : Subgroup K) ≤ H := by
  have hPn := sylow_normal P
  have hcop : (Nat.card (P : Subgroup K)).Coprime (P : Subgroup K).index := P.card_coprime_index
  obtain ⟨N, hN⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hNcard : (Nat.card (P : Subgroup K)).Coprime (Nat.card N) := by
    rw [← hN.symm.index_eq_card]; exact hcop
  have hcomm : ∀ x ∈ (P : Subgroup K), ∀ n ∈ N, Commute x n := fun x hx n hn =>
    commute_of_coprime_orderOf (Nat.Coprime.of_dvd (Subgroup.orderOf_dvd_natCard _ hx)
      (Subgroup.orderOf_dvd_natCard _ hn) hNcard)
  have hNn : N.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hN.sup_eq_top]
    refine sup_le (fun x hx => ?_) Subgroup.le_normalizer
    rw [Subgroup.mem_normalizer_iff]
    intro n
    constructor
    · intro hn
      rwa [(hcomm x hx n hn).eq, mul_inv_cancel_right]
    · intro hn
      have h1 := (hcomm x hx _ hn).eq
      have h2 : x * n * x⁻¹ = n := by
        have : x * (x * n * x⁻¹) = x * n := by rw [h1]; group
        exact mul_left_cancel this
      rwa [h2] at hn
  have htop : H ⊔ N = ⊤ := by
    apply frattini_nongenerating
    rw [eq_top_iff, ← hN.sup_eq_top]
    refine sup_le (h.trans (sup_le (le_sup_left.trans le_sup_left) le_sup_right))
      (le_sup_right.trans le_sup_left)
  intro x hx
  obtain ⟨y, hy, n, hn, hyn⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show x ∈ H ⊔ N by rw [htop]; trivial)
  have hy' : y = x * n⁻¹ := by rw [← hyn, mul_inv_cancel_right]
  have hpow : x ^ Nat.card N ∈ H := by
    have h1 : y ^ Nat.card N = x ^ Nat.card N := by
      rw [hy', (hcomm x hx _ (inv_mem hn)).mul_pow, inv_pow,
        orderOf_dvd_iff_pow_eq_one.mp (Subgroup.orderOf_dvd_natCard _ hn), inv_one, mul_one]
    exact h1 ▸ pow_mem hy _
  obtain ⟨t, ht⟩ := exists_pow_eq_self_of_coprime (x := x) (n := Nat.card N)
    (hNcard.symm.of_dvd_right (Subgroup.orderOf_dvd_natCard _ hx))
  exact ht ▸ pow_mem hpow t

/-- For a finite nilpotent group `K` and a prime `p`, the projection of `V(K)` onto `V_p` along the other
parts is a power map `v ↦ v ^ N`. -/
theorem exists_pow_proj {K : Type*} [Group K] [Finite K] [Group.IsNilpotent K] {p : ℕ}
    [Fact p.Prime] (P : Sylow p K) :
    ∃ N : ℕ, (∀ v : FrattiniQuot K,
        v ^ N ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K))) ∧
      ∀ v ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K)), v ^ N = v := by
  have hp : p.Prime := Fact.out
  obtain ⟨a, s, hs, hc⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := FrattiniQuot K)).ne' p hp.ne_one
  have hcop : (p ^ a).Coprime s := ((hp.coprime_iff_not_dvd).mpr hs).pow_left a
  obtain ⟨N, hN1, hN0⟩ := Nat.chineseRemainder hcop 1 0
  let P' : Sylow p (FrattiniQuot K) :=
    P.mapSurjective (f := QuotientGroup.mk' (frattini K)) (QuotientGroup.mk'_surjective _)
  refine ⟨N, fun v => ?_, fun v hv => ?_⟩
  · refine mem_sylow_of_pow P' (a := a) ?_
    obtain ⟨c, rfl⟩ := (Nat.modEq_zero_iff_dvd).mp hN0
    rw [← pow_mul, show s * c * p ^ a = (p ^ a * s) * c by ring, ← hc, pow_mul, pow_card_eq_one',
      one_pow]
  · obtain ⟨k, hk⟩ := P'.2 ⟨v, hv⟩
    have hk' : v ^ p ^ k = 1 := congrArg Subtype.val hk
    have hd : orderOf v ∣ p ^ a := by
      refine Nat.Coprime.dvd_of_dvd_mul_right (k := orderOf v) (n := s) ?_
        (hc ▸ orderOf_dvd_natCard v)
      exact Nat.Coprime.of_dvd_left (orderOf_dvd_of_pow_eq_one hk')
        (((hp.coprime_iff_not_dvd).mpr hs).pow_left k)
    conv_rhs => rw [← pow_one v]
    exact pow_eq_pow_iff_modEq.mpr (hN1.of_dvd hd)

end NilpotentDirectedCycles

end

section

namespace NilpotentDirectedCycles

universe u

/-- The index of the image of `H` in the image of the Sylow subgroup, as an order of a subgroup of
`K / HΦ(K)`. -/
theorem relIndex_map_frattini {K : Type*} [Group K] [Finite K] (H : Subgroup K) [H.Normal]
    (P : Subgroup K) :
    (H.map (QuotientGroup.mk' (frattini K)) ⊓ P.map (QuotientGroup.mk' (frattini K))).relIndex
        (P.map (QuotientGroup.mk' (frattini K))) =
      Nat.card (P.map (QuotientGroup.mk' (H ⊔ frattini K))) := by
  rw [Subgroup.inf_relIndex_right, ← Subgroup.relIndex_comap, Subgroup.comap_map_eq,
    QuotientGroup.ker_mk', ← Subgroup.relIndex_ker, QuotientGroup.ker_mk']

/-- The image of the Sylow `p`-subgroup in `K / H` is cyclic if and only if its image in `K / HΦ(K)`
has order `1` or `p`. -/
theorem isCyclic_map_sylow_iff {K : Type*} [Group K] [Finite K] [Group.IsNilpotent K] {p : ℕ}
    [Fact p.Prime] (P : Sylow p K) (H : Subgroup K) [H.Normal] :
    IsCyclic ((P : Subgroup K).map (QuotientGroup.mk' H)) ↔
      Nat.card ((P : Subgroup K).map (QuotientGroup.mk' (H ⊔ frattini K))) = 1 ∨
        Nat.card ((P : Subgroup K).map (QuotientGroup.mk' (H ⊔ frattini K))) = p := by
  have hp : p.Prime := Fact.out
  constructor
  · rintro ⟨⟨_, x, hx, rfl⟩, hg⟩
    refine (Nat.dvd_prime hp).mp ?_
    have hle : (P : Subgroup K).map (QuotientGroup.mk' (H ⊔ frattini K)) ≤
        Subgroup.zpowers (QuotientGroup.mk' (H ⊔ frattini K) x) := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨k, hk⟩ := hg ⟨_, y, hy, rfl⟩
      have hk' : ((x ^ k : K) : K ⧸ H) = (y : K ⧸ H) := congrArg Subtype.val hk
      refine ⟨k, ?_⟩
      change ((x ^ k : K) : K ⧸ (H ⊔ frattini K)) = (y : K ⧸ (H ⊔ frattini K))
      exact QuotientGroup.eq.mpr (Subgroup.mem_sup_left (QuotientGroup.eq.mp hk'))
    refine (Subgroup.card_dvd_of_le hle).trans ?_
    rw [Nat.card_zpowers]
    refine orderOf_dvd_of_pow_eq_one ?_
    have h1 : (x : FrattiniQuot K) ^ p = 1 :=
      primePart_pow P (Subgroup.mem_map_of_mem (QuotientGroup.mk' (frattini K)) hx)
    have h2 : x ^ p ∈ frattini K := (QuotientGroup.eq_one_iff _).mp h1
    exact (QuotientGroup.eq_one_iff (x ^ p)).mpr (Subgroup.mem_sup_right h2)
  · intro h
    have hc : IsCyclic ((P : Subgroup K).map (QuotientGroup.mk' (H ⊔ frattini K))) := by
      rcases h with h | h
      · have := (Nat.card_eq_one_iff_unique.mp h).1
        infer_instance
      · exact isCyclic_of_prime_card h
    obtain ⟨⟨_, x, hx, rfl⟩, hg⟩ := hc
    have hle : (P : Subgroup K) ≤ (H ⊔ Subgroup.zpowers x) ⊔ frattini K := by
      intro y hy
      obtain ⟨k, hk⟩ := hg ⟨_, y, hy, rfl⟩
      have hk' : ((x ^ k : K) : K ⧸ (H ⊔ frattini K)) = (y : K ⧸ (H ⊔ frattini K)) :=
        congrArg Subtype.val hk
      have h1 : (x ^ k)⁻¹ * y ∈ H ⊔ frattini K := QuotientGroup.eq.mp hk'
      have h2 : y = x ^ k * ((x ^ k)⁻¹ * y) := by group
      rw [h2]
      exact mul_mem (Subgroup.mem_sup_left (Subgroup.mem_sup_right ⟨k, rfl⟩))
        ((sup_le_sup_right le_sup_left _ : H ⊔ frattini K ≤ _) h1)
    have h1 := Subgroup.map_mono (f := QuotientGroup.mk' H) (sylow_le_of_le_sup_frattini P _ hle)
    rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq, MonoidHom.map_zpowers] at h1
    exact Subgroup.isCyclic_of_le h1

/-- `U(Γ)` is the image of `H(Γ)` in `V(K)`. -/
theorem map_gammaSubgroup {primes : Finset ℕ} {K : Type u} [Group K] [Finite K]
    [Group.IsNilpotent K] {m : ℕ} [NeZero m] {A : ZMod m → Set K} (d : RichData primes A)
    (Γ : Set (d.VecIndex × d.X)) :
    (d.gammaSubgroup Γ).map (QuotientGroup.mk' (frattini K)) = d.gammaSpan Γ := by
  unfold RichData.gammaSubgroup RichData.gammaSpan
  rw [Subgroup.map_normalClosure _ _ (QuotientGroup.mk'_surjective _)]
  have hset : (QuotientGroup.mk' (frattini K)) '' {h | ∃ (j : d.J) (i : Fin (d.r j)) (x : d.X),
        ((⟨j, i⟩ : d.VecIndex), x) ∈ Γ ∧ h = d.label j x i.succ * (d.label j x 0)⁻¹} =
      {v | ∃ (e : d.VecIndex) (x : d.X), (e, x) ∈ Γ ∧ v = d.act x (d.vec e.1 e.2)} := by
    ext v
    constructor
    · rintro ⟨_, ⟨j, i, x, h, rfl⟩, rfl⟩
      exact ⟨⟨j, i⟩, x, h, d.label_eq j x i⟩
    · rintro ⟨⟨j, i⟩, x, h, rfl⟩
      exact ⟨_, ⟨j, i, x, h, rfl⟩, d.label_eq j x i⟩
  rw [hset]
  apply le_antisymm _ Subgroup.closure_le_normalClosure
  have hn : ∀ S : Subgroup (FrattiniQuot K), S.Normal := fun S =>
    ⟨fun a ha b => by rwa [frattiniQuot_mul_comm b a, mul_inv_cancel_right]⟩
  have := hn (Subgroup.closure
    {v | ∃ (e : d.VecIndex) (x : d.X), (e, x) ∈ Γ ∧ v = d.act x (d.vec e.1 e.2)})
  exact Subgroup.normalClosure_le_normal Subgroup.subset_closure

/-- Let `K` be a finite nilpotent group, `d` the data of a rich `L(K; A)`, and `Γ` a set of pairs
`(e, x)`. Then `U(Γ)` is the image of `H(Γ)` in `V(K) = K / Φ(K)`. Let further `p` be a prime, `P = K_p`
the Sylow `p`-subgroup and `V_p` its image in `V(K)`. Then

* `K_p ≤ H(Γ)` if and only if `U_p(Γ) = V_p`;
* the `p`-part of `K / H(Γ)`, which is the image of `K_p`, is cyclic if and only if `U_p(Γ)` has
  codimension at most 1 in the `F_p`-space `V_p`, that is, index `1` or `p`. -/
theorem lem_gamma {primes : Finset ℕ} {K : Type u} [Group K] [Finite K] [Group.IsNilpotent K]
    {m : ℕ} [NeZero m] {A : ZMod m → Set K} (d : RichData primes A)
    (Γ : Set (d.VecIndex × d.X)) :
    (d.gammaSubgroup Γ).map (QuotientGroup.mk' (frattini K)) = d.gammaSpan Γ ∧
      ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p K),
        ((P : Subgroup K) ≤ d.gammaSubgroup Γ ↔
          d.gammaSpanPart Γ P = (P : Subgroup K).map (QuotientGroup.mk' (frattini K))) ∧
        (IsCyclic ((P : Subgroup K).map (QuotientGroup.mk' (d.gammaSubgroup Γ))) ↔
          (d.gammaSpanPart Γ P).relIndex
              ((P : Subgroup K).map (QuotientGroup.mk' (frattini K))) = 1 ∨
            (d.gammaSpanPart Γ P).relIndex
              ((P : Subgroup K).map (QuotientGroup.mk' (frattini K))) = p) := by
  have h1 := map_gammaSubgroup d Γ
  refine ⟨h1, fun p _ P => ⟨?_, ?_⟩⟩
  · unfold RichData.gammaSpanPart
    rw [inf_eq_right, ← h1, Subgroup.map_le_iff_le_comap, Subgroup.comap_map_eq,
      QuotientGroup.ker_mk']
    exact ⟨fun h => h.trans le_sup_left, sylow_le_of_le_sup_frattini P _⟩
  · unfold RichData.gammaSpanPart
    rw [← h1, relIndex_map_frattini]
    exact isCyclic_map_sylow_iff P _

end NilpotentDirectedCycles

end

section

namespace NilpotentDirectedCycles

/-- If `L(K / H; C mod H)` has a directed Hamiltonian cycle, then representatives and labels can be
chosen along it: the data `LiftData A C H` of Lemma 1 exist. -/
theorem exists_liftData {K : Type*} [Group K] [Finite K] {m : ℕ} [NeZero m] {A C : ZMod m → Set K}
    (hC : ∀ i, (C i).Nonempty) (hCA : ∀ i, C i ⊆ A i) (H : Subgroup K) [H.Normal]
    (h : HasHamCycle (layeredDigraph (layersMod C H))) : Nonempty (LiftData A C H) := by
  unfold HasHamCycle at h
  rw [Nat.card_prod, Nat.card_zmod] at h
  obtain ⟨c, hc, hadj⟩ := h
  choose rep hrep using fun n => QuotientGroup.mk_surjective (c n).2
  have hlab : ∀ n, ∃ a ∈ C (c n).1, (c (n + 1)).2 = (c n).2 * (a : K ⧸ H) := by
    intro n
    obtain ⟨-, _, ⟨a, ha, rfl⟩, h⟩ := hadj n
    exact ⟨a, ha, h⟩
  choose lab hlabC hlabs using hlab
  have hpair : (fun n => ((c n).1, (rep n : K ⧸ H))) = c := funext fun n => Prod.ext rfl (hrep n)
  exact ⟨{ nonempty := hC
           subset := hCA
           idx := fun n => (c n).1
           rep := rep
           lab := lab
           bijective := by rw [hpair]; exact hc
           adj := fun n => by rw [hrep, hrep]; exact hadj n
           lab_mem := hlabC
           rep_succ := fun n => by rw [hrep, hrep]; exact hlabs n }⟩

end NilpotentDirectedCycles

end

section

namespace NilpotentDirectedCycles

universe u

/-- If the `N`-th powers of the elements of a set lie in the subgroup `U` of `V(K)`, so do the `N`-th
powers of the elements of the subgroup it generates. -/
theorem pow_mem_of_mem_closure {K : Type*} [Group K] [Finite K] [Group.IsNilpotent K]
    {S : Set (FrattiniQuot K)} {U : Subgroup (FrattiniQuot K)} {N : ℕ} (h : ∀ v ∈ S, v ^ N ∈ U)
    {w : FrattiniQuot K} (hw : w ∈ Subgroup.closure S) : w ^ N ∈ U := by
  induction hw using Subgroup.closure_induction with
  | mem v hv => exact h v hv
  | one => rw [one_pow]; exact one_mem U
  | mul a b _ _ ha hb =>
    have hab : Commute a b := frattiniQuot_mul_comm a b
    rw [hab.mul_pow]
    exact mul_mem ha hb
  | inv a _ ha => rw [inv_pow]; exact inv_mem ha

/-- `x` of order prime to `p` acts trivially on the image `V_p` of the Sylow `p`-subgroup. -/
theorem act_eq_of_mem {primes : Finset ℕ} {K : Type u} [Group K] [Finite K] [Group.IsNilpotent K]
    {m : ℕ} [NeZero m] {A : ZMod m → Set K} (d : RichData primes A) {p : ℕ} [Fact p.Prime]
    (P : Sylow p K) {x : d.X} (hx : (orderOf x).Coprime p) {v : FrattiniQuot K}
    (hv : v ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K))) : d.act x v = v := by
  obtain ⟨k, hk, rfl⟩ := hv
  exact d.act_trivial p Fact.out x hx P k hk

/-- Case I, the parts `U_p(Γ)` for `Γ = E × X_{p'}`: at `p` it is the part of the span of the `v_e`, at
every other prime `q` it is all of `V_q`. -/
theorem gammaSpanPart_caseone {primes : Finset ℕ} {K : Type u} [Group K] [Finite K]
    [Group.IsNilpotent K] {m : ℕ} [NeZero m] {A : ZMod m → Set K} (d : RichData primes A)
    {p : ℕ} [Fact p.Prime] (P : Sylow p K)
    (Γ : Set (d.VecIndex × d.X)) (hΓ : Γ = {q | (orderOf q.2).Coprime p}) :
    d.gammaSpanPart Γ P =
        Subgroup.closure (Set.range fun e : d.VecIndex => d.vec e.1 e.2) ⊓
          (P : Subgroup K).map (QuotientGroup.mk' (frattini K)) ∧
      ∀ q : ℕ, q.Prime → q ≠ p → ∀ Q : Sylow q K,
        d.gammaSpanPart Γ Q = (Q : Subgroup K).map (QuotientGroup.mk' (frattini K)) := by
  have hp : p.Prime := Fact.out
  have hmem : ∀ (e : d.VecIndex) (x : d.X), (orderOf x).Coprime p →
      d.act x (d.vec e.1 e.2) ∈ d.gammaSpan Γ := fun e x hx =>
    Subgroup.subset_closure ⟨e, x, by rw [hΓ]; exact hx, rfl⟩
  constructor
  · unfold RichData.gammaSpanPart
    apply le_antisymm
    · refine le_inf ?_ inf_le_right
      rintro u ⟨hu, huP⟩
      obtain ⟨N, hN1, hN2⟩ := exists_pow_proj P
      rw [← hN2 u huP]
      refine pow_mem_of_mem_closure ?_ hu
      rintro _ ⟨e, x, hex, rfl⟩
      rw [hΓ] at hex
      rw [← map_pow, act_eq_of_mem d P hex (hN1 _)]
      have he : d.vec e.1 e.2 ∈
          Subgroup.closure (Set.range fun e : d.VecIndex => d.vec e.1 e.2) :=
        Subgroup.subset_closure ⟨e, rfl⟩
      exact pow_mem he N
    · refine inf_le_inf_right _ ((Subgroup.closure_le _).mpr ?_)
      rintro _ ⟨e, rfl⟩
      have h := hmem e 1 (by rw [orderOf_one]; exact Nat.coprime_one_left p)
      rwa [map_one] at h
  · intro q hq hqp Q
    have : Fact q.Prime := ⟨hq⟩
    unfold RichData.gammaSpanPart
    rw [inf_eq_right]
    intro u hu
    obtain ⟨N, hN1, hN2⟩ := exists_pow_proj Q
    rw [← hN2 u hu]
    refine pow_mem_of_mem_closure ?_
      (show u ∈ Subgroup.closure {v | ∃ j x, ∃ i : Fin (d.r j), v = d.act x (d.vec j i)} by
        rw [d.generate]; trivial)
    rintro _ ⟨j, x, i, rfl⟩
    obtain ⟨a, b, rfl, ⟨k, hk⟩, hb⟩ := exists_mul_primePart hp x
    have ha : (orderOf a).Coprime q := by
      rw [hk]; exact ((Nat.coprime_primes hp hq).mpr hqp.symm).pow_left k
    rw [map_mul, MulAut.mul_apply, ← map_pow, act_eq_of_mem d Q ha (hN1 _)]
    exact pow_mem (hmem ⟨j, i⟩ b hb) N

/-- A walk of `L(K; A)` gives a walk of `L(K / H; A mod H)`. -/
theorem reflTransGen_layersMod {K : Type*} [Group K] {m : ℕ} [NeZero m] {A : ZMod m → Set K}
    (H : Subgroup K) [H.Normal] (h : ∀ x y, Relation.ReflTransGen (layeredDigraph A).Adj x y) :
    ∀ y z, Relation.ReflTransGen (layeredDigraph (layersMod A H)).Adj y z := by
  rintro ⟨i, y⟩ ⟨j, z⟩
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
  refine (h (i, y) (j, z)).lift (fun q => (q.1, (q.2 : K ⧸ H))) ?_
  rintro a b ⟨h1, c, hc, h2⟩
  exact ⟨h1, c, ⟨c, hc, rfl⟩, by change (b.2 : K ⧸ H) = _; rw [h2]; rfl⟩

/-- A rich layered digraph is strongly connected. -/
theorem rich_connected {primes : Finset ℕ} {K : Type u} [Group K] [Finite K] [Group.IsNilpotent K]
    {m : ℕ} [NeZero m] {A : ZMod m → Set K} (d : RichData primes A) :
    ∀ x y, Relation.ReflTransGen (layeredDigraph A).Adj x y := by
  refine lem_differences A d.nonempty (eq_top_iff.mpr ?_)
  rw [← d.generate]
  refine Subgroup.closure_mono ?_
  rintro _ ⟨j, x, i, rfl⟩
  refine ⟨d.layer j x, _, ⟨d.label j x i.succ, ?_, d.label j x 0, ?_, rfl⟩,
    (d.label_eq j x i).symm⟩ <;> rw [d.layer_eq] <;> exact ⟨_, rfl⟩

/-- Case I. Let `K` be a finite nilpotent group and `d` the data of a rich `L(K; A)`. Let `p` be a prime,
`P = K_p`, and suppose the vectors `v_e` do not span `V_p`: the image `V_p` of `K_p` in `V(K)` is not
contained in the subgroup generated by the `v_e`. Let `Γ = E × X_{p'}`, where `X_{p'}` is the set of
elements of `X` of order prime to `p`, and `H = H(Γ)`. Then

* `U_p(Γ)` is the `p`-part of the span of the `v_e`, and it is not `V_p`;
* `U_q(Γ) = V_q` for every prime `q ≠ p`;
* `K / H` is a non-trivial `p`-group;
* with all labels kept in all layers (`C = A`), the quotient `L(K / H; A mod H)` is strongly connected
  and has a Hamiltonian cycle, given with labels as Lemma 1 takes it (`LiftData A A H`);
* the layers `n(j, x)`, `x` in `X_{p'}`, are reserved, and `H` is the normal closure of the differences
  of their labels. -/
theorem lem_caseone {primes : Finset ℕ} {K : Type u} [Group K] [Finite K] [Group.IsNilpotent K]
    {m : ℕ} [NeZero m] {A : ZMod m → Set K} (d : RichData primes A)
    {p : ℕ} [Fact p.Prime] (P : Sylow p K)
    (hP : ¬ (P : Subgroup K).map (QuotientGroup.mk' (frattini K)) ≤
      Subgroup.closure (Set.range fun e : d.VecIndex => d.vec e.1 e.2))
    (Γ : Set (d.VecIndex × d.X)) (hΓ : Γ = {q | (orderOf q.2).Coprime p}) :
    d.gammaSpanPart Γ P =
        Subgroup.closure (Set.range fun e : d.VecIndex => d.vec e.1 e.2) ⊓
          (P : Subgroup K).map (QuotientGroup.mk' (frattini K)) ∧
      d.gammaSpanPart Γ P ≠ (P : Subgroup K).map (QuotientGroup.mk' (frattini K)) ∧
      (∀ q : ℕ, q.Prime → q ≠ p → ∀ Q : Sylow q K,
        d.gammaSpanPart Γ Q = (Q : Subgroup K).map (QuotientGroup.mk' (frattini K))) ∧
      IsPGroup p (K ⧸ d.gammaSubgroup Γ) ∧
      Nontrivial (K ⧸ d.gammaSubgroup Γ) ∧
      (∀ y z, Relation.ReflTransGen
        (layeredDigraph (layersMod A (d.gammaSubgroup Γ))).Adj y z) ∧
      Nonempty (LiftData A A (d.gammaSubgroup Γ)) ∧
      (∀ j x, (orderOf x).Coprime p → Reserved A (d.gammaSubgroup Γ) (d.layer j x)) ∧
      d.gammaSubgroup Γ = Subgroup.normalClosure
        (⋃ n ∈ {n | ∃ j x, (orderOf x).Coprime p ∧ n = d.layer j x}, layerDifferences A n) := by
  obtain ⟨hUp, hUq⟩ := gammaSpanPart_caseone d P Γ hΓ
  have hne : d.gammaSpanPart Γ P ≠ (P : Subgroup K).map (QuotientGroup.mk' (frattini K)) :=
    fun h => hP (by rw [← h, hUp]; exact inf_le_left)
  have hgam := (lem_gamma d Γ).2
  have hpg : IsPGroup p (K ⧸ d.gammaSubgroup Γ) := by
    refine IsPGroup.of_card (n := (d.gammaSubgroup Γ).index.primeFactorsList.length) ?_
    refine Nat.eq_prime_pow_of_unique_prime_dvd Subgroup.index_ne_zero_of_finite ?_
    intro q hq hdvd
    by_contra hqp
    have : Fact q.Prime := ⟨hq⟩
    let Q : Sylow q K := default
    exact Q.not_dvd_index (hdvd.trans (Subgroup.index_dvd_of_le
      ((hgam q Q).1.mpr (hUq q hq hqp Q))))
  have hnt : Nontrivial (K ⧸ d.gammaSubgroup Γ) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro h
    refine hne ((hgam p P).1.mp fun x _ => ?_)
    exact (QuotientGroup.eq_one_iff x).mp (Subsingleton.elim _ _)
  have hconn := reflTransGen_layersMod (d.gammaSubgroup Γ) (rich_connected d)
  have hlab : ∀ j x, (orderOf x).Coprime p → ∀ i : Fin (d.r j + 1),
      (d.label j x i : K ⧸ d.gammaSubgroup Γ) = (d.label j x 0 : K ⧸ d.gammaSubgroup Γ) := by
    intro j x hx i
    refine Fin.cases rfl (fun i => ?_) i
    rw [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]
    exact Subgroup.subset_normalClosure ⟨j, i, x, by rw [hΓ]; exact hx, rfl⟩
  have hres : ∀ j x, (orderOf x).Coprime p →
      Reserved A (d.gammaSubgroup Γ) (d.layer j x) := by
    intro j x hx a ha b hb
    rw [d.layer_eq] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨i', rfl⟩ := hb
    rw [hlab j x hx i, hlab j x hx i']
  refine ⟨hUp, hne, hUq, hpg, hnt, hconn, ?_, hres, ?_⟩
  · exact exists_liftData d.nonempty (fun _ => subset_rfl) _
      (lem_pgroup hpg _ (fun i => (d.nonempty i).image _) hconn)
  · apply le_antisymm
    · refine Subgroup.normalClosure_mono ?_
      rintro _ ⟨j, i, x, hx, rfl⟩
      rw [hΓ] at hx
      refine Set.mem_biUnion (x := d.layer j x) ⟨j, x, hx, rfl⟩ ?_
      refine ⟨_, ?_, _, ?_, rfl⟩ <;> rw [d.layer_eq] <;> exact ⟨_, rfl⟩
    · refine Subgroup.normalClosure_le_normal ?_
      intro h hh
      obtain ⟨n, ⟨j, x, hx, rfl⟩, a, ha, b, hb, rfl⟩ := Set.mem_iUnion₂.mp hh
      have := hres j x hx a ha b hb
      rwa [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv] at this

end NilpotentDirectedCycles

end

section

namespace NilpotentDirectedCycles

universe u

/-- In a commutative group: if the `N`-th powers of the elements of `S` lie in `U`, so do the `N`-th
powers of the elements of the subgroup generated by `S`. -/
theorem pow_mem_of_closure {W : Type*} [Group W] (hc : ∀ a b : W, a * b = b * a) {S : Set W}
    {U : Subgroup W} {N : ℕ} (h : ∀ s ∈ S, s ^ N ∈ U) :
    ∀ w ∈ Subgroup.closure S, w ^ N ∈ U := by
  intro w hw
  induction hw using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => rw [one_pow]; exact one_mem U
  | mul x y _ _ hx hy => rw [(show Commute x y from hc x y).mul_pow]; exact mul_mem hx hy
  | inv x _ hx => rw [inv_pow]; exact inv_mem hx

/-- The Frattini quotient of a non-trivial finite group is non-trivial. -/
theorem frattiniQuot_nontrivial (K : Type*) [Group K] [Finite K] [Nontrivial K] :
    Nontrivial (FrattiniQuot K) := by
  refine QuotientGroup.nontrivial_iff.mpr fun h => ?_
  exact bot_ne_top (frattini_nongenerating (K := (⊥ : Subgroup K)) (by rw [h, sup_top_eq]))

namespace RichData

variable {primes : Finset ℕ} {K : Type u} [Group K] [Finite K] [Group.IsNilpotent K]
  {m : ℕ} [NeZero m] {A : ZMod m → Set K}

/-- `U(Γ)` grows with `Γ`. -/
theorem gammaSpan_mono (d : RichData primes A) {Γ Γ' : Set (d.VecIndex × d.X)} (h : Γ ⊆ Γ') :
    d.gammaSpan Γ ≤ d.gammaSpan Γ' :=
  Subgroup.closure_mono fun _ ⟨e, x, hq, hv⟩ => ⟨e, x, h hq, hv⟩

/-- The vector `x · v_e` of a pair `(e, x)` in `Γ` lies in `U(Γ)`. -/
theorem act_vec_mem (d : RichData primes A) {Γ : Set (d.VecIndex × d.X)} {e : d.VecIndex} {x : d.X}
    (h : (e, x) ∈ Γ) : d.act x (d.vec e.1 e.2) ∈ d.gammaSpan Γ :=
  Subgroup.subset_closure ⟨e, x, h, rfl⟩

/-- There are a set `Γ₀` maximal with `U(Γ₀ × 1) ≠ V(K)` and `e` outside `Γ₀`; then `U(Γ₀ × 1)` and `v_e`
generate `V(K)`. -/
theorem exists_maximal (d : RichData primes A) [Nontrivial K]
    (hspan : Subgroup.closure (Set.range fun e : d.VecIndex => d.vec e.1 e.2) = ⊤) :
    ∃ (Γ₀ : Set d.VecIndex) (e : d.VecIndex),
      Maximal (fun S : Set d.VecIndex => d.gammaSpan (S ×ˢ {1}) ≠ ⊤) Γ₀ ∧ e ∉ Γ₀ ∧
      d.gammaSpan (Γ₀ ×ˢ {1}) ⊔ Subgroup.zpowers (d.vec e.1 e.2) = ⊤ := by
  have := frattiniQuot_nontrivial K
  have h0 : d.gammaSpan ((∅ : Set d.VecIndex) ×ˢ {1}) ≠ ⊤ := by
    have : d.gammaSpan ((∅ : Set d.VecIndex) ×ˢ {1}) = ⊥ := by
      rw [eq_bot_iff, gammaSpan, Subgroup.closure_le]
      rintro v ⟨e, x, h, -⟩
      exact h.1.elim
    rw [this]; exact bot_ne_top
  obtain ⟨Γ₀, -, hmax⟩ := (Set.toFinite
    {S : Set d.VecIndex | d.gammaSpan (S ×ˢ {1}) ≠ ⊤}).exists_le_maximal h0
  have hex : ∃ e, e ∉ Γ₀ := by
    by_contra hcon
    push Not at hcon
    apply hmax.prop
    rw [eq_top_iff, ← hspan, Subgroup.closure_le]
    rintro _ ⟨e, rfl⟩
    have := d.act_vec_mem (Γ := Γ₀ ×ˢ {1}) (e := e) (x := 1) ⟨hcon e, rfl⟩
    rwa [map_one, MulAut.one_apply] at this
  obtain ⟨e, he⟩ := hex
  refine ⟨Γ₀, e, hmax, he, ?_⟩
  have h1 : d.gammaSpan ((insert e Γ₀) ×ˢ {1}) = ⊤ := by
    by_contra hne
    exact he (hmax.le_of_ge hne (Set.subset_insert e Γ₀) (Set.mem_insert e Γ₀))
  rw [eq_top_iff, ← h1, gammaSpan, Subgroup.closure_le]
  rintro v ⟨f, x, ⟨hf, hx⟩, rfl⟩
  obtain rfl : x = 1 := hx
  rcases hf with rfl | hf
  · rw [map_one, MulAut.one_apply]
    exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  · exact Subgroup.mem_sup_left (d.act_vec_mem ⟨hf, rfl⟩)

section Prime

variable {p : ℕ} [Fact p.Prime]

/-- The Sylow `p`-subgroup of a finite nilpotent group is unique. -/
theorem sylow_eq (P P' : Sylow p K) : P' = P := by
  have hn : (P : Subgroup K).Normal :=
    (Group.isNilpotent_of_finite_tfae (G := K)).out 0 3 rfl rfl |>.mp inferInstance p ‹_› P
  have := Sylow.unique_of_normal P hn
  exact Subsingleton.elim _ _

/-- `X` preserves `V_p(K)`. -/
theorem act_mem_part (d : RichData primes A) (P : Sylow p K) (y : d.X) {v : FrattiniQuot K}
    (hv : v ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K))) :
    d.act y v ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K)) := by
  obtain ⟨N, hN⟩ := exists_primePart (K := K) p
  have h := (hN P).1 (d.act y v)
  rwa [← map_pow, (hN P).2 v hv] at h

/-- Elements of `X` of order prime to `p` fix `V_p(K)`. -/
theorem act_eq_self (d : RichData primes A) (P : Sylow p K) {y : d.X} (hy : (orderOf y).Coprime p)
    {v : FrattiniQuot K} (hv : v ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K))) :
    d.act y v = v := by
  obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hv
  exact d.act_trivial p Fact.out y hy P k hk

/-- If `U(Γ)` and `v` generate `V(K)` and `U_p(Γ) ≠ V_p`, then `U_p(Γ)` is the kernel on `V_p` of a
homomorphism `φ` to `F_p`, trivial on the other parts, with `φ(v) ≠ 0`. -/
theorem exists_phi (d : RichData primes A) (P : Sylow p K) {N : ℕ}
    (hN : (∀ w : FrattiniQuot K, w ^ N ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K))) ∧
      ∀ v ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K)), v ^ N = v)
    {Γ : Set (d.VecIndex × d.X)} {v : FrattiniQuot K}
    (htop : d.gammaSpan Γ ⊔ Subgroup.zpowers v = ⊤)
    (hne : d.gammaSpanPart Γ P ≠ (P : Subgroup K).map (QuotientGroup.mk' (frattini K))) :
    ∃ φ : FrattiniQuot K →* Multiplicative (ZMod p),
      (∀ w, φ w = 1 ↔ w ^ N ∈ d.gammaSpan Γ) ∧ φ v ≠ 1 := by
  refine exists_hyperplaneHom frattiniQuot_mul_comm htop (fun w => primePart_pow P (hN.1 w)) ?_
  by_contra hcon
  push Not at hcon
  exact hne (le_antisymm inf_le_right fun w hw => ⟨hN.2 w hw ▸ hcon w, hw⟩)

/-- If `U_p` is invariant under `X_p`, then `φ(x · v) = φ(v)` for all `x` in `X` and `v` in `V_p`. -/
theorem phi_act (d : RichData primes A) (P : Sylow p K) {U : Subgroup (FrattiniQuot K)}
    {φ : FrattiniQuot K →* Multiplicative (ZMod p)}
    (hφ : ∀ v ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K)), (φ v = 1 ↔ v ∈ U))
    (hinv : ∀ y : d.X, (∃ k, orderOf y = p ^ k) → ∀ v ∈ U, d.act y v ∈ U) (y : d.X) :
    ∀ v ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K)), φ (d.act y v) = φ v := by
  intro v hv
  obtain ⟨a, b, rfl, ⟨k, hk⟩, hb⟩ := exists_mul_primePart (Fact.out : p.Prime) y
  rw [map_mul, MulAut.mul_apply, d.act_eq_self P hb hv]
  refine hom_act_eq φ (d.act a) (k := k) ?_ _ (fun v hv => d.act_mem_part P a hv) ?_ v hv
  · rw [← map_pow, ← hk, pow_orderOf_eq_one, map_one]
  · intro w hw h1
    exact (hφ _ (d.act_mem_part P a hw)).mpr (hinv a ⟨k, hk⟩ w ((hφ w hw).mp h1))

/-- If `U_p(Γ₀ × 1)` is not invariant under `X_p`, there are `g` in `Γ₀` and `x` in `X_p` with
`φ(x · v_g) ≠ 0`. -/
theorem exists_bad (d : RichData primes A) (P : Sylow p K) {Γ₀ : Set d.VecIndex}
    {φ : FrattiniQuot K →* Multiplicative (ZMod p)}
    (hφ : ∀ v ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K)),
      (φ v = 1 ↔ v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P))
    (hinv : ¬ ∀ y : d.X, (∃ k, orderOf y = p ^ k) → ∀ v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P,
      d.act y v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P) :
    ∃ (g : d.VecIndex) (x : d.X), g ∈ Γ₀ ∧ (∃ k, orderOf x = p ^ k) ∧
      φ (d.act x (d.vec g.1 g.2)) ≠ 1 := by
  by_contra hcon
  push Not at hcon
  refine hinv fun y hy v hv => (hφ _ (d.act_mem_part P y hv.2)).mp ?_
  have hle : d.gammaSpan (Γ₀ ×ˢ {1}) ≤ (φ.comp (d.act y).toMonoidHom).ker := by
    rw [gammaSpan, Subgroup.closure_le]
    rintro w ⟨g, x, ⟨hg, hx⟩, rfl⟩
    obtain rfl : x = 1 := hx
    rw [map_one, MulAut.one_apply]
    exact hcon g y hg hy
  exact hle hv.1

/-- Adding to `Γ₀ × 1` pairs `(g_q, x_q)` with `g_q` in `Γ₀` and `x_q` in `X_q`, for primes `q ≠ p`,
does not change `U_p`. -/
theorem part_eq_of_not_mem (d : RichData primes A) (P : Sylow p K) {Γ₀ : Set d.VecIndex}
    {B : Finset ℕ} {g : ℕ → d.VecIndex} {x : ℕ → d.X}
    (hB : ∀ q ∈ B, q.Prime ∧ g q ∈ Γ₀ ∧ ∃ k, orderOf (x q) = q ^ k) (hp : p ∉ B) :
    d.gammaSpanPart (Γ₀ ×ˢ {1} ∪ {r | ∃ q ∈ B, r = (g q, x q)}) P =
      d.gammaSpanPart (Γ₀ ×ˢ {1}) P := by
  obtain ⟨N, hN⟩ := exists_primePart (K := K) p
  refine le_antisymm (fun v hv => ⟨?_, hv.2⟩)
    (inf_le_inf_right _ (d.gammaSpan_mono Set.subset_union_left))
  rw [← (hN P).2 v hv.2]
  refine pow_mem_of_closure frattiniQuot_mul_comm ?_ v hv.1
  rintro w ⟨e, y, (h | ⟨q, hq, h⟩), rfl⟩
  · exact pow_mem (d.act_vec_mem h) N
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain ⟨hqp, hg, k, hk⟩ := hB q hq
    have hcop : (orderOf (x q)).Coprime p := by
      rw [hk]
      exact ((Nat.coprime_primes hqp (Fact.out : p.Prime)).mpr fun h => hp (h ▸ hq)).pow_left k
    rw [← map_pow, d.act_eq_self P hcop ((hN P).1 _)]
    have := d.act_vec_mem (Γ := Γ₀ ×ˢ {1}) (e := g q) (x := 1) ⟨hg, rfl⟩
    rw [map_one, MulAut.one_apply] at this
    exact pow_mem this N

/-- If `U(Γ)` contains the kernel of `φ` on `V_p` and an element `u` with `φ(u) ≠ 0`, then
`U_p(Γ) = V_p`. -/
theorem part_eq_top (d : RichData primes A) (P : Sylow p K) {N : ℕ}
    (hN : (∀ w : FrattiniQuot K, w ^ N ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K))) ∧
      ∀ v ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K)), v ^ N = v)
    {Γ Γ' : Set (d.VecIndex × d.X)} (hsub : Γ ⊆ Γ')
    {φ : FrattiniQuot K →* Multiplicative (ZMod p)}
    (hφ : ∀ w, φ w = 1 ↔ w ^ N ∈ d.gammaSpan Γ)
    {u : FrattiniQuot K} (hu : u ∈ d.gammaSpan Γ') (hu1 : φ u ≠ 1) :
    d.gammaSpanPart Γ' P = (P : Subgroup K).map (QuotientGroup.mk' (frattini K)) := by
  refine le_antisymm inf_le_right fun w hw => ⟨?_, hw⟩
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp
    (mem_zpowers_of_prime_card hcard hu1 (g' := φ w))
  have h1 : (w * (u ^ n)⁻¹) ^ N ∈ d.gammaSpan Γ' := by
    refine d.gammaSpan_mono hsub ((hφ _).mp ?_)
    rw [map_mul, map_inv, map_zpow, hn, mul_inv_cancel]
  rw [(show Commute w (u ^ n)⁻¹ from frattiniQuot_mul_comm _ _).mul_pow, hN.2 w hw] at h1
  exact (Subgroup.mul_mem_cancel_right _ (pow_mem (inv_mem (zpow_mem hu n)) N)).mp h1

/-- If `U_p` is the kernel of a homomorphism to `F_p` on `V_p`, its index in `V_p` is `1` or `p`. -/
theorem relIndex_part (d : RichData primes A) (P : Sylow p K) {Γ : Set (d.VecIndex × d.X)}
    {φ : FrattiniQuot K →* Multiplicative (ZMod p)}
    (hφ : ∀ v ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K)),
      (φ v = 1 ↔ v ∈ d.gammaSpanPart Γ P)) :
    (d.gammaSpanPart Γ P).relIndex ((P : Subgroup K).map (QuotientGroup.mk' (frattini K))) = 1 ∨
      (d.gammaSpanPart Γ P).relIndex
        ((P : Subgroup K).map (QuotientGroup.mk' (frattini K))) = p := by
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have h : (d.gammaSpanPart Γ P).subgroupOf
      ((P : Subgroup K).map (QuotientGroup.mk' (frattini K))) =
      (φ.comp (Subgroup.subtype _)).ker := by
    ext v
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    exact (hφ v v.2).symm
  rw [Subgroup.relIndex, h, Subgroup.index_ker]
  refine (Nat.dvd_prime Fact.out).mp ?_
  exact (Subgroup.card_subgroup_dvd_card _).trans hcard.dvd

end Prime

end RichData

end NilpotentDirectedCycles

end

section

namespace NilpotentDirectedCycles

universe u

/-- A non-empty finite set `D₀` with a property `good`: there is a subset `B` without good members such
that `D₀ \ B` is non-empty, and has one element or only good ones. -/
theorem exists_split (D₀ : Finset ℕ) (h : D₀.Nonempty) (good : ℕ → Prop) :
    ∃ B ⊆ D₀, (∀ p ∈ B, ¬ good p) ∧ (D₀ \ B).Nonempty ∧
      ((D₀ \ B).card = 1 ∨ ∀ p ∈ D₀ \ B, good p) := by
  classical
  by_cases hg : ∃ p ∈ D₀, good p
  · obtain ⟨p, hp, hgp⟩ := hg
    refine ⟨D₀.filter fun p => ¬ good p, Finset.filter_subset _ _,
      fun q hq => (Finset.mem_filter.mp hq).2, ⟨p, ?_⟩, Or.inr fun q hq => ?_⟩
    · exact Finset.mem_sdiff.mpr ⟨hp, fun h => (Finset.mem_filter.mp h).2 hgp⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hq
      by_contra h3
      exact h2 (Finset.mem_filter.mpr ⟨h1, h3⟩)
  · push Not at hg
    obtain ⟨p, hp⟩ := h
    have h1 : D₀ \ D₀.erase p = {p} := Finset.sdiff_erase_self hp
    refine ⟨D₀.erase p, Finset.erase_subset _ _, fun q hq => hg q (Finset.mem_of_mem_erase hq), ?_, ?_⟩
    · rw [h1]; exact Finset.singleton_nonempty p
    · rw [h1]; exact Or.inl (Finset.card_singleton p)

/-- The primes dividing `|K / H(Γ)|` are those with `U_p(Γ) ≠ V_p`. -/
theorem mem_primeFactors_quotient {primes : Finset ℕ} {K : Type u} [Group K] [Finite K]
    [Group.IsNilpotent K] {m : ℕ} [NeZero m] {A : ZMod m → Set K} (d : RichData primes A)
    (Γ : Set (d.VecIndex × d.X)) (p : ℕ) :
    p ∈ (Nat.card (K ⧸ d.gammaSubgroup Γ)).primeFactors ↔ p.Prime ∧ ∃ P : Sylow p K,
      d.gammaSpanPart Γ P ≠ (P : Subgroup K).map (QuotientGroup.mk' (frattini K)) := by
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    have : Fact p.Prime := ⟨hp⟩
    let P : Sylow p K := default
    refine ⟨hp, P, fun h => ?_⟩
    have hle := (((lem_gamma d Γ).2 p P).1).mpr h
    let Q := P.mapSurjective (f := QuotientGroup.mk' (d.gammaSubgroup Γ))
      (QuotientGroup.mk'_surjective _)
    refine Q.ne_bot_of_dvd_card hdvd ?_
    change (P : Subgroup K).map (QuotientGroup.mk' (d.gammaSubgroup Γ)) = ⊥
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact hle
  · rintro ⟨hp, P, hne⟩
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨hp, ?_, Nat.card_pos.ne'⟩
    let Q := P.mapSurjective (f := QuotientGroup.mk' (d.gammaSubgroup Γ))
      (QuotientGroup.mk'_surjective _)
    rcases Q.2.card_eq_or_dvd with h | h
    · exfalso
      apply hne
      refine (((lem_gamma d Γ).2 p P).1).mp ?_
      have h1 : (P : Subgroup K).map (QuotientGroup.mk' (d.gammaSubgroup Γ)) = ⊥ :=
        Subgroup.card_eq_one.mp h
      rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h1
    · exact h.trans (Subgroup.card_subgroup_dvd_card _)

/-- If every `U_p(Γ)` has index `1` or `p` in `V_p`, then `K / H(Γ)` is cyclic. -/
theorem isCyclic_quotient {primes : Finset ℕ} {K : Type u} [Group K] [Finite K]
    [Group.IsNilpotent K] {m : ℕ} [NeZero m] {A : ZMod m → Set K} (d : RichData primes A)
    (Γ : Set (d.VecIndex × d.X))
    (h : ∀ p : ℕ, p.Prime → ∀ P : Sylow p K,
      (d.gammaSpanPart Γ P).relIndex ((P : Subgroup K).map (QuotientGroup.mk' (frattini K))) = 1 ∨
      (d.gammaSpanPart Γ P).relIndex
        ((P : Subgroup K).map (QuotientGroup.mk' (frattini K))) = p) :
    IsCyclic (K ⧸ d.gammaSubgroup Γ) := by
  have hZ : IsZGroup (K ⧸ d.gammaSubgroup Γ) := by
    refine ⟨fun p hp Q => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    let P : Sylow p K := default
    have h1 := (((lem_gamma d Γ).2 p P).2).mpr (h p hp P)
    rw [RichData.sylow_eq (P.mapSurjective (f := QuotientGroup.mk' (d.gammaSubgroup Γ))
      (QuotientGroup.mk'_surjective _)) Q]
    exact h1
  infer_instance

/-- Case II, the choice of `Γ`. Let `K ≠ 1` be a finite nilpotent group, `primes` a finite set of `t`
numbers that contains every prime dividing `|K|`, `d` the data of a rich `L(K; A)`, and suppose the
`v_e`, `e` in `E`, span `V(K)`. Write `U_p`, `V_p` for the `p`-parts. A map `φ_p : V_p → F_p` is given as
a homomorphism on all of `V(K)`; it is trivial on the other parts, and `F_p` is written multiplicatively,
so `φ_p(v) = 0` reads `φ p v = 1`. An element of `X_p` is an element of `X` of `p`-power order. There are
`Γ₀ ⊆ E`, `e` in `E`, finite sets of primes `D₀`, `B`, `D`, elements `g_p` of `E` and `x_p` of `X`, maps
`φ_p` and a set `Γ` of pairs such that

* `Γ₀` is maximal with `U(Γ₀ × 1) ≠ V(K)`, and `e` is not in `Γ₀`;
* `D₀` is the set of primes `p` with `U_p(Γ₀ × 1) ≠ V_p`, and it is non-empty;
* for `p` in `D₀`: `U_p(Γ₀ × 1)` is the kernel of `φ_p` on `V_p`, and `φ_p(v_e) ≠ 0`;
* if `p` in `D₀` is good, that is, `U_p(Γ₀ × 1)` is invariant under `X_p`, then `φ_p(x·v) = φ_p(v)` for
  all `x` in `X` and `v` in `V_p`;
* `B ⊆ D₀`, and for `p` in `B`: `p` is not good, `g_p` is in `Γ₀`, `x_p` is in `X_p`, and
  `φ_p(x_p·v_{g_p}) ≠ 0`;
* `Γ` is `Γ₀ × 1` together with the pairs `(g_p, x_p)`, `p` in `B`, and `U_p(Γ) = U_p(Γ₀ × 1)` for every
  prime `p` outside `B`;
* `D = D₀ \ B` is the set of primes `p` with `U_p(Γ) ≠ V_p`, it is non-empty, and `|D| + |B| ≤ t`;
* `K / H(Γ)` is cyclic, and the primes dividing its order are those in `D`;
* `|D| = 1`, or all `p` in `D` are good;
* at most `1 + |B|` copies `x` occur in `Γ`. -/
theorem lem_choice {primes : Finset ℕ} {K : Type u} [Group K] [Finite K] [Nontrivial K]
    [Group.IsNilpotent K] (hK : (Nat.card K).primeFactors ⊆ primes)
    {m : ℕ} [NeZero m] {A : ZMod m → Set K} (d : RichData primes A)
    (hspan : Subgroup.closure (Set.range fun e : d.VecIndex => d.vec e.1 e.2) = ⊤) :
    ∃ (Γ₀ : Set d.VecIndex) (e : d.VecIndex) (D₀ B D : Finset ℕ) (g : ℕ → d.VecIndex) (x : ℕ → d.X)
      (φ : ∀ p : ℕ, FrattiniQuot K →* Multiplicative (ZMod p)) (Γ : Set (d.VecIndex × d.X)),
      Maximal (fun S : Set d.VecIndex => d.gammaSpan (S ×ˢ {1}) ≠ ⊤) Γ₀ ∧
      e ∉ Γ₀ ∧
      (∀ p, p ∈ D₀ ↔ p.Prime ∧ ∃ P : Sylow p K, d.gammaSpanPart (Γ₀ ×ˢ {1}) P ≠
        (P : Subgroup K).map (QuotientGroup.mk' (frattini K))) ∧
      D₀.Nonempty ∧
      (∀ p ∈ D₀, ∀ P : Sylow p K,
        (∀ v ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K)),
          (φ p v = 1 ↔ v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P)) ∧
        φ p (d.vec e.1 e.2) ≠ 1 ∧
        ((∀ y : d.X, (∃ k, orderOf y = p ^ k) → ∀ v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P,
            d.act y v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P) →
          ∀ y : d.X, ∀ v ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K)),
            φ p (d.act y v) = φ p v)) ∧
      B ⊆ D₀ ∧
      (∀ p ∈ B,
        (∀ P : Sylow p K, ¬ ∀ y : d.X, (∃ k, orderOf y = p ^ k) →
          ∀ v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P, d.act y v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P) ∧
        g p ∈ Γ₀ ∧ (∃ k, orderOf (x p) = p ^ k) ∧
        φ p (d.act (x p) (d.vec (g p).1 (g p).2)) ≠ 1) ∧
      Γ = Γ₀ ×ˢ {1} ∪ {q | ∃ p ∈ B, q = (g p, x p)} ∧
      (∀ p : ℕ, p.Prime → p ∉ B → ∀ P : Sylow p K,
        d.gammaSpanPart Γ P = d.gammaSpanPart (Γ₀ ×ˢ {1}) P) ∧
      D = D₀ \ B ∧
      (∀ p, p ∈ D ↔ p.Prime ∧ ∃ P : Sylow p K, d.gammaSpanPart Γ P ≠
        (P : Subgroup K).map (QuotientGroup.mk' (frattini K))) ∧
      D.Nonempty ∧
      D.card + B.card ≤ primes.card ∧
      IsCyclic (K ⧸ d.gammaSubgroup Γ) ∧
      (Nat.card (K ⧸ d.gammaSubgroup Γ)).primeFactors = D ∧
      (D.card = 1 ∨ ∀ p ∈ D, ∀ P : Sylow p K, ∀ y : d.X, (∃ k, orderOf y = p ^ k) →
        ∀ v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P, d.act y v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P) ∧
      {y : d.X | ∃ f, (f, y) ∈ Γ}.ncard ≤ 1 + B.card := by
  classical
  obtain ⟨Γ₀, e, hmax, he, htop⟩ := d.exists_maximal hspan
  let D₀ : Finset ℕ := (Nat.card K).primeFactors.filter fun p => ∃ P : Sylow p K,
    d.gammaSpanPart (Γ₀ ×ˢ {1}) P ≠ (P : Subgroup K).map (QuotientGroup.mk' (frattini K))
  have hD₀ : ∀ p, p ∈ D₀ ↔ p.Prime ∧ ∃ P : Sylow p K, d.gammaSpanPart (Γ₀ ×ˢ {1}) P ≠
      (P : Subgroup K).map (QuotientGroup.mk' (frattini K)) := by
    intro p
    refine ⟨fun h => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1,
      (Finset.mem_filter.mp h).2⟩, fun ⟨hp, P, hP⟩ => Finset.mem_filter.mpr ⟨?_, P, hP⟩⟩
    have : Fact p.Prime := ⟨hp⟩
    refine Nat.mem_primeFactors.mpr ⟨hp, ?_, Nat.card_pos.ne'⟩
    rcases P.2.card_eq_or_dvd with h | h
    · have h1 : (P : Subgroup K) = ⊥ := Subgroup.card_eq_one.mp h
      refine absurd (le_antisymm inf_le_right ?_) hP
      rw [h1, Subgroup.map_bot]
      exact bot_le
    · exact h.trans (Subgroup.card_subgroup_dvd_card _)
  have hne : D₀.Nonempty := by
    by_contra hcon
    apply hmax.prop
    let P : ∀ p : (Nat.card K).primeFactors, Sylow p K := fun p => default
    have h1 : d.gammaSpan Set.univ = ⊤ := by
      rw [eq_top_iff, ← d.generate, Subgroup.closure_le]
      rintro v ⟨j, x, i, rfl⟩
      exact d.act_vec_mem (e := ⟨j, i⟩) (Set.mem_univ _)
    rw [eq_top_iff, ← h1, d.gammaSpan_eq_iSup Set.univ P]
    refine iSup_le fun p => ?_
    have h2 : d.gammaSpanPart (Γ₀ ×ˢ {1}) (P p) =
        (P p : Subgroup K).map (QuotientGroup.mk' (frattini K)) := by
      by_contra h3
      exact hcon ⟨p, (hD₀ p).mpr ⟨Nat.prime_of_mem_primeFactors p.2, P p, h3⟩⟩
    exact inf_le_right.trans (h2.ge.trans inf_le_left)
  have hφ : ∀ p, ∃ φ : FrattiniQuot K →* Multiplicative (ZMod p), p ∈ D₀ → ∃ N : ℕ,
      (∀ P : Sylow p K,
        (∀ w : FrattiniQuot K, w ^ N ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K))) ∧
        ∀ v ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K)), v ^ N = v) ∧
      (∀ w, φ w = 1 ↔ w ^ N ∈ d.gammaSpan (Γ₀ ×ˢ {1})) ∧ φ (d.vec e.1 e.2) ≠ 1 := by
    intro p
    by_cases hp : p ∈ D₀
    · obtain ⟨hpp, P, hP⟩ := (hD₀ p).mp hp
      have : Fact p.Prime := ⟨hpp⟩
      obtain ⟨N, hN⟩ := exists_primePart (K := K) p
      obtain ⟨φ, h1, h2⟩ := d.exists_phi P (hN P) htop hP
      exact ⟨φ, fun _ => ⟨N, hN, h1, h2⟩⟩
    · exact ⟨1, fun h => absurd h hp⟩
  choose φ hφ using hφ
  have hker : ∀ p ∈ D₀, ∀ P : Sylow p K,
      ∀ v ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K)),
        (φ p v = 1 ↔ v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P) := by
    intro p hp P v hv
    obtain ⟨N, hN, h1, -⟩ := hφ p hp
    rw [h1, (hN P).2 v hv]
    exact ⟨fun h => ⟨h, hv⟩, fun h => h.1⟩
  obtain ⟨B, hBD, hBbad, hDne, hDgood⟩ := exists_split D₀ hne fun p => ∀ P : Sylow p K,
    ∀ y : d.X, (∃ k, orderOf y = p ^ k) → ∀ v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P,
      d.act y v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P
  have hBbad' : ∀ p ∈ B, ∀ P : Sylow p K, ¬ ∀ y : d.X, (∃ k, orderOf y = p ^ k) →
      ∀ v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P, d.act y v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P := by
    intro p hp P h
    have : Fact p.Prime := ⟨((hD₀ p).mp (hBD hp)).1⟩
    exact hBbad p hp fun P' => RichData.sylow_eq P P' ▸ h
  have hgx : ∀ p, ∃ (g : d.VecIndex) (x : d.X), p ∈ B → g ∈ Γ₀ ∧ (∃ k, orderOf x = p ^ k) ∧
      φ p (d.act x (d.vec g.1 g.2)) ≠ 1 := by
    intro p
    by_cases hp : p ∈ B
    · have : Fact p.Prime := ⟨((hD₀ p).mp (hBD hp)).1⟩
      let P : Sylow p K := default
      obtain ⟨g, x, h⟩ := d.exists_bad P (hker p (hBD hp) P) (hBbad' p hp P)
      exact ⟨g, x, fun _ => h⟩
    · exact ⟨e, 1, fun h => absurd h hp⟩
  choose g x hgx using hgx
  let Γ : Set (d.VecIndex × d.X) := Γ₀ ×ˢ {1} ∪ {q | ∃ p ∈ B, q = (g p, x p)}
  have hother : ∀ p : ℕ, p.Prime → p ∉ B → ∀ P : Sylow p K,
      d.gammaSpanPart Γ P = d.gammaSpanPart (Γ₀ ×ˢ {1}) P := by
    intro p hp hpB P
    have : Fact p.Prime := ⟨hp⟩
    exact d.part_eq_of_not_mem P
      (fun q hq => ⟨((hD₀ q).mp (hBD hq)).1, (hgx q hq).1, (hgx q hq).2.1⟩) hpB
  have hfull : ∀ p ∈ B, ∀ P : Sylow p K, d.gammaSpanPart Γ P =
      (P : Subgroup K).map (QuotientGroup.mk' (frattini K)) := by
    intro p hp P
    have : Fact p.Prime := ⟨((hD₀ p).mp (hBD hp)).1⟩
    obtain ⟨N, hN, h1, -⟩ := hφ p (hBD hp)
    exact d.part_eq_top P (hN P) Set.subset_union_left h1
      (d.act_vec_mem (Or.inr ⟨p, hp, rfl⟩)) (hgx p hp).2.2
  have hD : ∀ p, p ∈ D₀ \ B ↔ p.Prime ∧ ∃ P : Sylow p K, d.gammaSpanPart Γ P ≠
      (P : Subgroup K).map (QuotientGroup.mk' (frattini K)) := by
    intro p
    rw [Finset.mem_sdiff, hD₀]
    constructor
    · rintro ⟨⟨hp, P, hP⟩, hpB⟩
      exact ⟨hp, P, by rwa [hother p hp hpB P]⟩
    · rintro ⟨hp, P, hP⟩
      have hpB : p ∉ B := fun h => hP (hfull p h P)
      exact ⟨⟨hp, P, by rwa [← hother p hp hpB P]⟩, hpB⟩
  refine ⟨Γ₀, e, D₀, B, D₀ \ B, g, x, φ, Γ, hmax, he, hD₀, hne, ?_, hBD, ?_, rfl, hother, rfl, hD,
    hDne, ?_, ?_, ?_, hDgood, ?_⟩
  · intro p hp P
    have : Fact p.Prime := ⟨((hD₀ p).mp hp).1⟩
    obtain ⟨N, -, -, h2⟩ := hφ p hp
    exact ⟨hker p hp P, h2, fun h => d.phi_act P (hker p hp P) h⟩
  · exact fun p hp => ⟨hBbad' p hp, hgx p hp⟩
  · rw [Finset.card_sdiff_add_card_eq_card hBD]
    exact Finset.card_le_card ((Finset.filter_subset _ _).trans hK)
  · refine isCyclic_quotient d Γ fun p hp P => ?_
    have : Fact p.Prime := ⟨hp⟩
    by_cases hpD : p ∈ D₀ \ B
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hpD
      rw [hother p hp h2 P]
      exact d.relIndex_part P (hker p h1 P)
    · left
      have h : d.gammaSpanPart Γ P = (P : Subgroup K).map (QuotientGroup.mk' (frattini K)) := by
        by_contra h
        exact hpD ((hD p).mpr ⟨hp, P, h⟩)
      rw [h, Subgroup.relIndex_self]
  · ext p
    rw [mem_primeFactors_quotient, hD]
  · have hsub : {y : d.X | ∃ f, (f, y) ∈ Γ} ⊆ ((insert 1 (B.image x) : Finset d.X) : Set d.X) := by
      rintro y ⟨f, (h | ⟨p, hp, h⟩)⟩
      · exact Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inl h.2))
      · obtain ⟨-, rfl⟩ := Prod.mk.inj h
        exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x hp))
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    have h1 := Finset.card_insert_le (1 : d.X) (B.image x)
    have h2 := Finset.card_image_le (s := B) (f := x)
    omega

end NilpotentDirectedCycles

end

section

namespace NilpotentDirectedCycles

universe u

/-- If every `p` in `D` excludes at most one of the numbers `0, …, |D|`, then one of them is excluded by
no `p` in `D`. -/
theorem exists_index_not_bad (D : Finset ℕ) (bad : ℕ → ℕ → Prop)
    (h : ∀ p ∈ D, ∀ s ≤ D.card, ∀ s' ≤ D.card, bad p s → bad p s' → s = s') :
    ∃ s ≤ D.card, ∀ p ∈ D, ¬ bad p s := by
  by_contra hcon
  push Not at hcon
  choose! f hfD hf using hcon
  have hmaps : Set.MapsTo f (Finset.range (D.card + 1) : Set ℕ) D := fun s hs =>
    hfD s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
  obtain ⟨s, hs, s', hs', hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hmaps
  have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs')
  exact hne (h _ (hfD s h1) s h1 s' h2 (hf s h1) (heq ▸ hf s' h2))

/-- A homomorphism to `Z_p` is trivial on every element whose order is a power of another prime. -/
theorem map_eq_one_of_orderOf_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) {K : Type*}
    [Group K] (f : K →* Multiplicative (ZMod p)) {x : K} {k : ℕ} (hx : x ^ q ^ k = 1) : f x = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : orderOf (f x) ∣ q ^ k := orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hx, map_one])
  have h2 : orderOf (f x) ∣ p := by
    have h := orderOf_dvd_natCard (f x)
    rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at h
  have hc : (q ^ k).Coprime p := ((Nat.coprime_primes hq hp).mpr hne).pow_left k
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc h1 h2)

/-- Two homomorphisms from a finite group to `Z_p` that agree on a Sylow `p`-subgroup are equal. -/
theorem hom_eq_of_sylow {p : ℕ} (hp : p.Prime) {K : Type*} [Group K] [Finite K] (P : Sylow p K)
    (f g : K →* Multiplicative (ZMod p)) (h : ∀ x ∈ P, f x = g x) : f = g := by
  have htop : f.eqLocus g = ⊤ := by
    rw [← Subgroup.index_eq_one]
    by_contra hne
    obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd hne
    have : Fact q.Prime := ⟨hq⟩
    by_cases hqp : q = p
    · subst hqp
      exact P.not_dvd_index (hdvd.trans (Subgroup.index_dvd_of_le fun x hx => h x hx))
    · let Q : Sylow q K := default
      refine Q.not_dvd_index (hdvd.trans (Subgroup.index_dvd_of_le fun x hx => ?_))
      obtain ⟨k, hk⟩ := Q.2 ⟨x, hx⟩
      have hk' : x ^ q ^ k = 1 := congrArg Subtype.val hk
      change f x = g x
      rw [map_eq_one_of_orderOf_pow hp hq hqp f hk', map_eq_one_of_orderOf_pow hp hq hqp g hk']
  exact MonoidHom.ext fun x => (htop ▸ Subgroup.mem_top x : x ∈ f.eqLocus g)

/-- An element `y` of a finite cyclic group generates it if for every prime `p` dividing the order some
homomorphism to `Z_p` is non-trivial at `y`. -/
theorem zpowers_eq_top_of_hom {Q : Type*} [Group Q] [Finite Q] [IsCyclic Q] (y : Q)
    (h : ∀ p ∈ (Nat.card Q).primeFactors, ∃ f : Q →* Multiplicative (ZMod p), f y ≠ 1) :
    Subgroup.zpowers y = ⊤ := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Q)
  have hog : orderOf g = Nat.card Q := orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨k, rfl⟩ := (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr (hg y)
  have hcop : (orderOf g).Coprime k := by
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpk hpg => ?_)
    obtain ⟨f, hf⟩ := h p (Nat.mem_primeFactors.mpr ⟨hp, hog ▸ hpg, Nat.card_pos.ne'⟩)
    apply hf
    obtain ⟨c, rfl⟩ := hpk
    have hpow : f g ^ p = 1 := by
      have h := pow_card_eq_one' (x := f g)
      rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at h
    change f (g ^ (p * c)) = 1
    rw [map_pow, pow_mul, hpow, one_pow]
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_zpowers]
  change orderOf (g ^ k) = _
  rw [hcop.orderOf_pow, hog]

end NilpotentDirectedCycles

end

section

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

end

section

namespace NilpotentDirectedCycles

universe u

/-- Case II, the quotient cycle. Let `primes` be a finite set of primes, `t` its number of elements, every
prime in it greater than `t` (in the source: the primes dividing `|G|`). Let `K ≠ 1` be a finite nilpotent
group such that every prime dividing `|K|` is in `primes`, `d` the data of a rich `L(K; A)`, and suppose
the `v_e`, `e` in `E`, span `V(K)`. Then there are a set `Γ` of pairs `(e, x)` and label sets `C` such
that, with `H = H(Γ)`,

* `H ≠ K`;
* the `C i` are non-empty subsets of the `A i`, and the quotient `L(K / H; C mod H)` has a Hamiltonian
  cycle, given with labels as Lemma 1 takes it (`LiftData A C H`);
* every layer `n(j, x)` with an element `((j, i), x)` of `Γ` keeps exactly the labels `C(Γ)` and is
  reserved, and `H` is the normal closure of the differences of the labels `C` of these layers.

`Γ` may be empty; then `H = 1`, and the cycle is one of `L(K; A)` itself. -/
theorem lem_casetwo {primes : Finset ℕ} (hprimes : ∀ p ∈ primes, p.Prime)
    (ht : ∀ p ∈ primes, primes.card < p)
    {K : Type u} [Group K] [Finite K] [Nontrivial K] [Group.IsNilpotent K]
    (hK : (Nat.card K).primeFactors ⊆ primes)
    {m : ℕ} [NeZero m] {A : ZMod m → Set K} (d : RichData primes A)
    (hspan : Subgroup.closure (Set.range fun e : d.VecIndex => d.vec e.1 e.2) = ⊤) :
    ∃ (Γ : Set (d.VecIndex × d.X)) (C : ZMod m → Set K),
      d.gammaSubgroup Γ ≠ ⊤ ∧
      Nonempty (LiftData A C (d.gammaSubgroup Γ)) ∧
      (∀ (j : d.J) (i : Fin (d.r j)) (x : d.X), ((⟨j, i⟩ : d.VecIndex), x) ∈ Γ →
        C (d.layer j x) = d.gammaLabels Γ j x ∧
          Reserved C (d.gammaSubgroup Γ) (d.layer j x)) ∧
      d.gammaSubgroup Γ = Subgroup.normalClosure
        (⋃ n ∈ {n | ∃ (j : d.J) (i : Fin (d.r j)) (x : d.X),
          ((⟨j, i⟩ : d.VecIndex), x) ∈ Γ ∧ n = d.layer j x}, layerDifferences C n) := by
  classical
  obtain ⟨Γ₀, e, D₀, B, D, g, y, φ, Γ, -, -, hD₀, -, hφ, -, -, hΓ, hUB, hD, -, hDne, hcard, hcyc,
    hprime, hgood, hused⟩ := lem_choice hK d hspan
  have hDD₀ : ∀ p ∈ D, p ∈ D₀ ∧ p ∉ B := fun p hp => by
    rw [hD] at hp
    exact Finset.mem_sdiff.mp hp
  have hDp : ∀ p ∈ D, p.Prime := fun p hp => ((hD₀ p).mp (hDD₀ p hp).1).1
  have hDprimes : ∀ p ∈ D, p ∈ primes := by
    intro p hp
    rw [← hprime] at hp
    exact hK (Nat.primeFactors_mono (Subgroup.card_quotient_dvd_card _) Nat.card_pos.ne' hp)
  -- each `φ_p`, `p` in `D`, is trivial on `H(Γ)`
  have hker : ∀ p ∈ D, ∀ k ∈ d.gammaSubgroup Γ, φ p (k : FrattiniQuot K) = 1 := by
    intro p hp k hk
    have : Fact p.Prime := ⟨hDp p hp⟩
    let P : Sylow p K := default
    refine hom_eq_one_of_gammaSpan d Γ P (φ p) (fun v hv => ?_) _ ?_
    · rw [hUB p (hDp p hp) (hDD₀ p hp).2 P] at hv
      exact ((hφ p (hDD₀ p hp).1 P).1 v hv.2).mpr hv
    · rw [← (lem_gamma d Γ).1]
      exact Subgroup.mem_map_of_mem _ hk
  have hve : ∀ p ∈ D, φ p (d.vec e.1 e.2) ≠ 1 := fun p hp => (hφ p (hDD₀ p hp).1 default).2.1
  have hne : d.gammaSubgroup Γ ≠ ⊤ := by
    intro h
    obtain ⟨p, hp⟩ := hDne
    rw [← hprime, Nat.mem_primeFactors] at hp
    have : Subsingleton (K ⧸ d.gammaSubgroup Γ) := QuotientGroup.subsingleton_iff.mpr h
    have h1 : Nat.card (K ⧸ d.gammaSubgroup Γ) = 1 := Nat.card_unique
    rw [h1] at hp
    exact hp.1.one_lt.ne' (Nat.dvd_one.mp hp.2.1)
  -- the unused copies
  let F : Finset d.X := (Set.toFinite {x : d.X | ¬ ∃ f, (f, x) ∈ Γ}).toFinset
  have hF : ∀ x ∈ F, ∀ f, (f, x) ∉ Γ := fun x hx f hf =>
    ((Set.Finite.mem_toFinset _).mp hx) ⟨f, hf⟩
  have hFcard : D.card ≤ F.card := by
    have h1 : primes.card < Nat.card d.X := by
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := d.X)).ne'
      exact (ht p (d.primeFactors_subset
        (Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.card_pos.ne'⟩))).trans_le
          (Nat.le_of_dvd Nat.card_pos hdvd)
    have h2 := Set.ncard_add_ncard_compl {x : d.X | ∃ f, (f, x) ∈ Γ}
    have h3 : F.card = ({x : d.X | ∃ f, (f, x) ∈ Γ}ᶜ).ncard :=
      (Set.ncard_eq_toFinset_card _ _).symm
    omega
  obtain ⟨c₀, hc₀, hc₀'⟩ := exists_base_labels d
  -- it is enough to choose labels in the layers of unused copies
  suffices h : ∃ (f : d.VecIndex) (T : Finset d.X), T ⊆ F ∧ ∀ p ∈ D,
      (∏ n, φ p (c₀ n : FrattiniQuot K)) * ∏ x ∈ T, φ p (d.act x (d.vec f.1 f.2)) ≠ 1 by
    obtain ⟨f, T, hTF, hT⟩ := h
    obtain ⟨c, hc, hc', hprod⟩ := exists_changed_labels d c₀ hc₀ hc₀' f T
    obtain ⟨C, hC⟩ := exists_layers_of_labels d Γ c hc
      (fun j i x hi => hc' j x fun hx => hF x (hTF hx) _ hi) (fun p hp => by
        rw [hprime] at hp
        exact ⟨φ p, hker p hp, by rw [hprod]; exact hT p hp⟩)
    exact ⟨Γ, C, hne, hC⟩
  rcases hgood with h1 | hgood
  · -- one prime: change one label if the product is trivial
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
    have hp : p ∈ ({p} : Finset ℕ) := Finset.mem_singleton_self p
    by_cases h0 : ∏ n, φ p (c₀ n : FrattiniQuot K) = 1
    · obtain ⟨x, hx⟩ : F.Nonempty := Finset.card_pos.mp (by omega)
      have hf : ∃ f : d.VecIndex, φ p (d.act x (d.vec f.1 f.2)) ≠ 1 := by
        by_contra hcon
        push Not at hcon
        have hle : (⊤ : Subgroup (FrattiniQuot K)) ≤ ((φ p).comp (d.act x).toMonoidHom).ker := by
          rw [← hspan, Subgroup.closure_le]
          rintro _ ⟨f, rfl⟩
          exact hcon f
        have h2 : φ p (d.act x ((d.act x).symm (d.vec e.1 e.2))) = 1 :=
          hle (Subgroup.mem_top ((d.act x).symm (d.vec e.1 e.2)))
        rw [MulEquiv.apply_symm_apply] at h2
        exact hve p hp h2
      obtain ⟨f, hf⟩ := hf
      refine ⟨f, {x}, Finset.singleton_subset_iff.mpr hx, fun q hq => ?_⟩
      obtain rfl := Finset.mem_singleton.mp hq
      rw [h0, one_mul, Finset.prod_singleton]
      exact hf
    · refine ⟨e, ∅, Finset.empty_subset _, fun q hq => ?_⟩
      obtain rfl := Finset.mem_singleton.mp hq
      rwa [Finset.prod_empty, mul_one]
  · -- all primes good: each excludes at most one number `s` of changed labels
    have hinv : ∀ p ∈ D, ∀ x : d.X, φ p (d.act x (d.vec e.1 e.2)) = φ p (d.vec e.1 e.2) := by
      intro p hp x
      have : Fact p.Prime := ⟨hDp p hp⟩
      let P : Sylow p K := default
      exact hom_aut_eq (hDp p hp) P (φ p) (d.act x)
        ((hφ p (hDD₀ p hp).1 P).2.2 (hgood p hp P) x) _
    obtain ⟨s, hs, hbad⟩ := exists_index_not_bad D
      (fun p s => (∏ n, φ p (c₀ n : FrattiniQuot K)) * φ p (d.vec e.1 e.2) ^ s = 1) (by
        intro p hp s hs s' hs' h1 h2
        have : Fact p.Prime := ⟨hDp p hp⟩
        have hord : orderOf (φ p (d.vec e.1 e.2)) = p := by
          refine orderOf_eq_prime ?_ (hve p hp)
          have h := pow_card_eq_one' (x := φ p (d.vec e.1 e.2))
          rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at h
        have hlt : D.card < p := by
          have := ht p (hDprimes p hp)
          omega
        refine pow_injOn_Iio_orderOf (x := φ p (d.vec e.1 e.2)) ?_ ?_
          (mul_left_cancel (h1.trans h2.symm)) <;> rw [hord, Set.mem_Iio] <;> omega)
    obtain ⟨T, hTF, hTs⟩ := Finset.exists_subset_card_eq (hs.trans hFcard)
    refine ⟨e, T, hTF, fun p hp => ?_⟩
    rw [Finset.prod_congr rfl fun x _ => hinv p hp x, Finset.prod_const, hTs]
    exact hbad p hp

end NilpotentDirectedCycles

end

section

namespace NilpotentDirectedCycles

universe u

/-- Over the trivial group every layered digraph with non-empty label sets has a directed Hamiltonian
cycle: it runs once through the layers. -/
theorem hasHamCycle_of_subsingleton {K : Type*} [Group K] [Finite K] [Subsingleton K]
    {m : ℕ} [NeZero m] (A : ZMod m → Set K) (hA : ∀ i, (A i).Nonempty) :
    HasHamCycle (layeredDigraph A) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine lem_pgroup (q := 2) (fun x => ⟨0, Subsingleton.elim _ _⟩) A hA ?_
  have key : ∀ (n : ℕ) (x : ZMod m × K),
      Relation.ReflTransGen (layeredDigraph A).Adj x (x.1 + n, x.2) := by
    intro n x
    induction n with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ n ih =>
      obtain ⟨a, ha⟩ := hA (x.1 + n)
      exact ih.tail ⟨by push_cast; ring, a, ha, Subsingleton.elim _ _⟩
  intro x y
  have h := key (y.1 - x.1).val x
  rw [ZMod.natCast_zmod_val, add_sub_cancel, Subsingleton.elim x.2 y.2] at h
  exact h

/-- A subgroup of a finite group that contains a Sylow `p`-subgroup for every prime `p` is the whole
group. -/
theorem eq_top_of_sylow_le {K : Type*} [Group K] [Finite K] (M : Subgroup K)
    (h : ∀ p : ℕ, p.Prime → ∃ P : Sylow p K, (P : Subgroup K) ≤ M) : M = ⊤ := by
  rw [← Subgroup.index_eq_one]
  by_contra hne
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP⟩ := h p hp
  exact P.not_dvd_index (hdvd.trans (Subgroup.index_dvd_of_le hP))

/-- The induction step common to both cases: a Hamiltonian cycle of the quotient by a proper subgroup
`H`, the normal closure of the differences of a set `J` of reserved layers, lifts to `L(K; A)` as soon
as every rich layered digraph over `H` has a Hamiltonian cycle. The set `J` may be empty. -/
theorem hasHamCycle_of_lift {primes : Finset ℕ} {K : Type u} [Group K] [Finite K]
    [Group.IsNilpotent K] (hK : (Nat.card K).primeFactors ⊆ primes)
    {m : ℕ} [NeZero m] {A C : ZMod m → Set K} (hA : ∀ i, (A i).Nonempty)
    {H : Subgroup K} [H.Normal] (d : LiftData A C H) (hne : H ≠ ⊤) (J : Set (ZMod m))
    (hres : ∀ j ∈ J, Reserved C H j)
    (hH : H = Subgroup.normalClosure (⋃ j ∈ J, layerDifferences C j))
    (ih : ∀ {M : ℕ} [NeZero M] (B : ZMod M → Set H), IsRich primes B →
      HasHamCycle (layeredDigraph B)) :
    HasHamCycle (layeredDigraph A) := by
  refine (lem_1 A C hA H d).2 ?_
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · have hbot : H = ⊥ := by
      rw [hH, eq_bot_iff]
      exact Subgroup.normalClosure_le_normal (by simp)
    have : Subsingleton H := by rw [hbot]; infer_instance
    refine hasHamCycle_of_subsingleton _ fun n => ?_
    have hmem : d.rep n * d.lab n * (d.rep (n + 1))⁻¹ ∈ H := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, d.rep_succ n, mul_inv_cancel]
    exact ⟨⟨_, hmem⟩, d.lab n, d.lab_mem n, rfl, rfl⟩
  · have henum : ∀ j : J, ∃ (r : ℕ) (c : Fin (r + 1) → K), C j = Set.range c := by
      intro j
      obtain ⟨t, ht⟩ := d.nonempty j
      obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (C j)
      cases n with
      | zero => exact (e ⟨t, ht⟩).elim0
      | succ r =>
        refine ⟨r, fun i => e.symm i, ?_⟩
        ext x
        constructor
        · intro hx
          exact ⟨e ⟨x, hx⟩, by simp⟩
        · rintro ⟨i, rfl⟩
          exact (e.symm i).2
    choose r c hc using henum
    obtain ⟨R, -⟩ := lem_P hK d hne J hJ hres hH r c hc
    exact ih _ ⟨R⟩

end NilpotentDirectedCycles

end

section

open NilpotentDirectedCycles
universe u

theorem solution {primes : Finset ℕ} (hprimes : ∀ p ∈ primes, p.Prime)
    (ht : ∀ p ∈ primes, primes.card < p)
    {K : Type u} [Group K] [Finite K] [Group.IsNilpotent K]
    (hK : (Nat.card K).primeFactors ⊆ primes)
    {m : ℕ} [NeZero m] {A : ZMod m → Set K} (hA : IsRich primes A) :
    HasHamCycle (layeredDigraph A) := by
  obtain ⟨n, hn⟩ : ∃ n, Nat.card K = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing K m with
  | _ n ih =>
  obtain ⟨d⟩ := hA
  rcases subsingleton_or_nontrivial K with hs | hnt
  · exact hasHamCycle_of_subsingleton A d.nonempty
  have step : ∀ H : Subgroup K, H ≠ ⊤ → ∀ {M : ℕ} [NeZero M] (B : ZMod M → Set H),
      IsRich primes B → HasHamCycle (layeredDigraph B) := by
    intro H hne M _ B hB
    refine ih (Nat.card H) ?_
      ((Nat.primeFactors_mono (Subgroup.card_subgroup_dvd_card H) Nat.card_pos.ne').trans hK)
      hB rfl
    rw [← hn]
    exact lt_of_le_of_ne (Subgroup.card_le_card_group H) fun h => hne (Subgroup.eq_top_of_card_eq H h)
  by_cases hspan : Subgroup.closure (Set.range fun e : d.VecIndex => d.vec e.1 e.2) = ⊤
  · obtain ⟨Γ, C, hne, ⟨l⟩, hres, hH⟩ := lem_casetwo hprimes ht hK d hspan
    refine hasHamCycle_of_lift hK d.nonempty l hne _ ?_ hH (step _ hne)
    rintro _ ⟨j, i, x, hx, rfl⟩
    exact (hres j i x hx).2
  · obtain ⟨p, hp, P, hP⟩ : ∃ p : ℕ, p.Prime ∧ ∃ P : Sylow p K,
        ¬ (P : Subgroup K).map (QuotientGroup.mk' (frattini K)) ≤
          Subgroup.closure (Set.range fun e : d.VecIndex => d.vec e.1 e.2) := by
      by_contra hcon
      push Not at hcon
      apply hspan
      have h := eq_top_of_sylow_le ((Subgroup.closure (Set.range fun e : d.VecIndex =>
        d.vec e.1 e.2)).comap (QuotientGroup.mk' (frattini K))) fun p hp =>
          ⟨default, Subgroup.map_le_iff_le_comap.mp (hcon p hp default)⟩
      rw [eq_top_iff]
      intro v _
      obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective (frattini K) v
      exact Subgroup.mem_comap.mp (h ▸ Subgroup.mem_top k)
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨-, -, -, -, hnon, -, ⟨l⟩, hres, hH⟩ := lem_caseone d P hP _ rfl
    have hne : d.gammaSubgroup {q | (orderOf q.2).Coprime p} ≠ ⊤ := by
      intro h
      exact not_subsingleton _ (QuotientGroup.subsingleton_iff.mpr h)
    refine hasHamCycle_of_lift hK d.nonempty l hne _ ?_ hH (step _ hne)
    rintro _ ⟨j, x, hx, rfl⟩
    exact hres j x hx

end
