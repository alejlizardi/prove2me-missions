import NilpotentDirectedCycles.Defs.Gamma
import NilpotentDirectedCycles.Support.PrimePart
import NilpotentDirectedCycles.Support.SylowFrattini

/-! `U(Γ)` is the image of `H(Γ)`, and what this says prime by prime. -/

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
