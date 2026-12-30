import Definitions.Def_NilpotentDirectedCycles_FrattiniQuot
import Definitions.Def_NilpotentDirectedCycles_Layered
import Definitions.Def_NilpotentDirectedCycles_Lift
import Definitions.Def_NilpotentDirectedCycles_Reserved
import Definitions.Def_NilpotentDirectedCycles_Rich
import Theorems.Thm_NilpotentDirectedCycles_lem_2
import Theorems.Thm_NilpotentDirectedCycles_lem_copies
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic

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

end

section

open NilpotentDirectedCycles
universe u

theorem solution {primes : Finset ℕ} {K : Type u} [Group K] [Finite K] [Group.IsNilpotent K]
    (hK : (Nat.card K).primeFactors ⊆ primes)
    {m : ℕ} [NeZero m] {A C : ZMod m → Set K} {H : Subgroup K} [H.Normal] (d : LiftData A C H)
    (hne : H ≠ ⊤) (J : Set (ZMod m)) (hJ : J.Nonempty) (hres : ∀ j ∈ J, Reserved C H j)
    (hH : H = Subgroup.normalClosure (⋃ j ∈ J, layerDifferences C j))
    (r : J → ℕ) (c : (j : J) → Fin (r j + 1) → K) (hc : ∀ j : J, C j = Set.range (c j)) :
    ∃ (R : RichData primes d.liftLabels) (e : R.X ≃* K ⧸ H) (f : R.J ≃ J)
      (hr : ∀ j, R.r j = r (f j)),
      (∀ (x : R.X) (k : K) (h h' : H), (k : K ⧸ H) = e x → (h' : K) = k * h * k⁻¹ →
        R.act x (h : FrattiniQuot H) = (h' : FrattiniQuot H)) ∧
      (∀ j x, d.IsCopy (f j) (e x) (R.layer j x)) ∧
      (∀ j (i : Fin (R.r j)), ∃ h : H,
        (h : K) = c (f j) (Fin.cast (hr j) i).succ * (c (f j) 0)⁻¹ ∧
          R.vec j i = (h : FrattiniQuot H)) := by
  have hA : ∀ i, (A i).Nonempty := fun i => (d.nonempty i).mono (d.subset i)
  obtain ⟨act, hact, htriv⟩ := exists_conjAct H
  have hnt : Nontrivial (K ⧸ H) := QuotientGroup.nontrivial_iff.mpr hne
  have hJne : ∀ j : J, Reserved C H j := fun j => hres j j.2
  choose layer hlayer _ using fun (j : J) (x : K ⧸ H) =>
    (lem_copies A C hA H d j (hJne j) x).1
  have hcmem : ∀ (j : J) i, c j i ∈ C j := fun j i => by rw [hc j]; exact ⟨i, rfl⟩
  -- the labels of the copy `(j, x)`
  have hlab : ∀ (j : J) (x : K ⧸ H) (i : Fin (r j + 1)), ∃ h : H,
      (h : K) = d.rep (layer j x) * c j i * (d.rep (layer j x + 1))⁻¹ := by
    intro j x i
    have h := ((lem_copies A C hA H d j (hJne j) x).2 _ (hlayer j x)).1
    obtain ⟨y, -, hy⟩ := (Set.ext_iff.mp h _).mpr ⟨c j i, hcmem j i, rfl⟩
    exact ⟨y, hy⟩
  choose label hlabel using hlab
  have hrange : ∀ (j : J) (x : K ⧸ H), d.liftLabels (layer j x) = Set.range (label j x) := by
    intro j x
    have h := ((lem_copies A C hA H d j (hJne j) x).2 _ (hlayer j x)).1
    ext y
    constructor
    · intro hy
      obtain ⟨a, ha, hya⟩ := (Set.ext_iff.mp h _).mp ⟨y, hy, rfl⟩
      rw [hc j] at ha
      obtain ⟨i, rfl⟩ := ha
      exact ⟨i, Subtype.ext ((hlabel j x i).trans hya.symm)⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨y, hy, hya⟩ := (Set.ext_iff.mp h _).mpr ⟨c j i, hcmem j i, rfl⟩
      rwa [← Subtype.ext (hya.trans (hlabel j x i).symm)]
  -- the vectors `v_{j,i}`
  have hdiff : ∀ (j : J) (i : Fin (r j)), ∃ h : H, (h : K) = c j i.succ * (c j 0)⁻¹ := by
    intro j i
    refine ⟨⟨_, ?_⟩, rfl⟩
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      hJne j _ (hcmem j i.succ) _ (hcmem j 0), mul_inv_cancel]
  choose w hw using hdiff
  have hlabel_eq : ∀ (j : J) (x : K ⧸ H) (i : Fin (r j)),
      ((label j x i.succ * (label j x 0)⁻¹ : H) : FrattiniQuot H) =
        act x (w j i : FrattiniQuot H) := by
    intro j x i
    have hx := (hlayer j x).2.2
    refine (Eq.trans (by rw [hx]) (hact (d.rep (layer j x)) (w j i) _ ?_)).symm
    rw [Subgroup.coe_mul, Subgroup.coe_inv, hlabel, hlabel, hw]
    group
  have hgen : Subgroup.closure {v : FrattiniQuot H | ∃ (j : J) (x : K ⧸ H), ∃ i : Fin (r j),
      v = act x (w j i : FrattiniQuot H)} = ⊤ := by
    have hH' : H = Subgroup.normalClosure {g : K | ∃ i ∈ J, g ∈ layerDifferences C i} := by
      refine hH.trans (congrArg _ ?_)
      ext g
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    refine top_le_iff.mp ((lem_2 A C hA H d J hres hH').1.ge.trans ((Subgroup.closure_le _).mpr ?_))
    rintro v ⟨j, hj, x, n, hn, g, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    obtain rfl : n = layer ⟨j, hj⟩ x :=
      (lem_copies A C hA H d j (hres j hj) x).1.unique hn (hlayer ⟨j, hj⟩ x)
    rw [hrange] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨i', rfl⟩ := hb
    have key : ∀ i, ((label ⟨j, hj⟩ x i * (label ⟨j, hj⟩ x 0)⁻¹ : H) : FrattiniQuot H) ∈
        Subgroup.closure {v : FrattiniQuot H | ∃ (j : J) (x : K ⧸ H), ∃ i : Fin (r j),
          v = act x (w j i : FrattiniQuot H)} := by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [mul_inv_cancel]
        exact one_mem _
      · exact Subgroup.subset_closure ⟨⟨j, hj⟩, x, i, hlabel_eq _ x i⟩
    have h := mul_mem (key i) (inv_mem (key i'))
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul] at h
    have e : label ⟨j, hj⟩ x i * (label ⟨j, hj⟩ x 0)⁻¹ *
        (label ⟨j, hj⟩ x i' * (label ⟨j, hj⟩ x 0)⁻¹)⁻¹ =
        label ⟨j, hj⟩ x i * (label ⟨j, hj⟩ x i')⁻¹ := by group
    rwa [e] at h
  let R : RichData primes d.liftLabels :=
    { nonempty := fun n => by
        obtain ⟨y, hy, -⟩ := (Set.ext_iff.mp (d.coe_liftLabels n) _).mpr
          ⟨d.lab n, d.lab_mem n, rfl, rfl⟩
        exact ⟨y, hy⟩
      X := K ⧸ H
      primeFactors_subset := (Nat.primeFactors_mono (Subgroup.card_quotient_dvd_card H)
        Nat.card_pos.ne').trans hK
      act := act
      act_trivial := htriv
      J := J
      layer := layer
      layer_injective := by
        rintro ⟨j, x⟩ ⟨j', x'⟩ h
        dsimp only at h
        have h1 := hlayer j x
        rw [h] at h1
        exact Prod.ext (Subtype.ext (h1.2.1.symm.trans (hlayer j' x').2.1))
          (h1.2.2.symm.trans (hlayer j' x').2.2)
      r := r
      label := label
      layer_eq := hrange
      vec := fun j i => (w j i : FrattiniQuot H)
      label_eq := hlabel_eq
      generate := hgen }
  refine ⟨R, MulEquiv.refl _, Equiv.refl _, fun _ => rfl, ?_, hlayer, fun j i => ⟨w j i, hw j i, rfl⟩⟩
  intro x k h h' hx hh
  obtain rfl : (k : K ⧸ H) = x := hx
  exact hact k h h' hh

end
