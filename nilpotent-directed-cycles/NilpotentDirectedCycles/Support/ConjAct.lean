import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import NilpotentDirectedCycles.Support.FrattiniComm

/-! The action of `K / H` on `V(H)` by conjugation, for a normal subgroup `H` of a finite nilpotent
group `K`. -/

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

/-- An element of a quotient of a finite group whose order is prime to `p` has a representative whose
order is prime to `p`. -/
theorem exists_rep_coprime {K : Type*} [Group K] [Finite K] {H : Subgroup K} [H.Normal] {p : ℕ}
    (hp : p.Prime) (x : K ⧸ H) (hx : (orderOf x).Coprime p) :
    ∃ g : K, (g : K ⧸ H) = x ∧ (orderOf g).Coprime p := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨a, s, hs, hg⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' p hp.ne_one
  have hcop : (p ^ a).Coprime (orderOf (g : K ⧸ H)) := (hx.symm).pow_left a
  obtain ⟨t, ht⟩ := exists_pow_eq_self_of_coprime hcop
  refine ⟨(g ^ p ^ a) ^ t, ht, ?_⟩
  refine Nat.Coprime.of_dvd_left (orderOf_dvd_of_pow_eq_one (n := s) ?_)
    ((hp.coprime_iff_not_dvd.mpr hs).symm)
  rw [← pow_mul, ← pow_mul, mul_comm t s, ← mul_assoc, ← hg, pow_mul, pow_orderOf_eq_one, one_pow]

/-- `K / H` acts on `V(H)` by conjugation. For each prime `p` the elements of `K / H` of order prime to
`p` act trivially on `V_p(H)`. -/
theorem exists_conjAct {K : Type*} [Group K] [Finite K] [Group.IsNilpotent K] (H : Subgroup K)
    [H.Normal] : ∃ act : K ⧸ H →* MulAut (FrattiniQuot H),
      (∀ (k : K) (h h' : H), (h' : K) = k * h * k⁻¹ →
        act (k : K ⧸ H) (h : FrattiniQuot H) = (h' : FrattiniQuot H)) ∧
      ∀ p : ℕ, p.Prime → ∀ x : K ⧸ H, (orderOf x).Coprime p → ∀ P : Sylow p H, ∀ k ∈ P,
        act x (k : FrattiniQuot H) = (k : FrattiniQuot H) := by
  let q : MulAut H →* MulAut (FrattiniQuot H) :=
    { toFun := fun φ => QuotientGroup.congr (frattini H) (frattini H) φ
        (Subgroup.characteristic_iff_map_eq.mp inferInstance φ)
      map_one' := by
        ext v
        induction v using QuotientGroup.induction_on with | _ y
        rfl
      map_mul' := fun φ ψ => by
        ext v
        induction v using QuotientGroup.induction_on with | _ y
        rfl }
  have hq : ∀ (k : K) (h h' : H), (h' : K) = k * h * k⁻¹ →
      (q.comp MulAut.conjNormal) k (h : FrattiniQuot H) = (h' : FrattiniQuot H) := by
    intro k h h' e
    have : h' = MulAut.conjNormal k h := Subtype.ext (by rw [e, MulAut.conjNormal_apply])
    rw [this]
    rfl
  let act : K ⧸ H →* MulAut (FrattiniQuot H) :=
    QuotientGroup.lift H (q.comp MulAut.conjNormal) fun k hk => by
      ext v
      induction v using QuotientGroup.induction_on with | _ y
      rw [hq k y (⟨k, hk⟩ * y * ⟨k, hk⟩⁻¹) rfl]
      change ((⟨k, hk⟩ : H) : FrattiniQuot H) * (y : FrattiniQuot H) *
        ((⟨k, hk⟩ : H) : FrattiniQuot H)⁻¹ = (y : FrattiniQuot H)
      rw [frattiniQuot_mul_comm ((⟨k, hk⟩ : H) : FrattiniQuot H), mul_inv_cancel_right]
  have hact : ∀ (k : K) (h h' : H), (h' : K) = k * h * k⁻¹ →
      act (k : K ⧸ H) (h : FrattiniQuot H) = (h' : FrattiniQuot H) := hq
  refine ⟨act, hact, fun p hp x hx P k hk => ?_⟩
  obtain ⟨g, rfl, hg⟩ := exists_rep_coprime hp x hx
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := (IsPGroup.iff_orderOf.mp P.2) ⟨k, hk⟩
  have hk' : orderOf (k : K) = p ^ n := by
    rw [Subgroup.orderOf_coe, ← hn]
    exact Subgroup.orderOf_coe (⟨k, hk⟩ : (P : Subgroup H))
  have hc : Commute g (k : K) := commute_of_coprime_orderOf (by rw [hk']; exact hg.pow_right n)
  exact hact g k k (by rw [hc.eq, mul_inv_cancel_right])

end NilpotentDirectedCycles
