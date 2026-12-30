import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import NilpotentDirectedCycles.Support.FrattiniComm

/-! The projection of `V(K)` onto its `p`-part `V_p(K)` as a power map, and homomorphisms from an
abelian group to `F_p` whose kernel is given on the `p`-part. -/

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
