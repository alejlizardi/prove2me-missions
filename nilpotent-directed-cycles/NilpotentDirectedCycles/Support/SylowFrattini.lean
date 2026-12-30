import Mathlib.GroupTheory.SchurZassenhaus
import NilpotentDirectedCycles.Support.ConjAct

/-! The Sylow subgroups of a finite nilpotent group `K` against the Frattini subgroup, and the
projections of `V(K)` onto its parts `V_p(K)`. -/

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
