import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.TFAE

namespace NilpotentDirectedCycles

open scoped Pointwise

/-- The coset condition in three forms. Let `G ≠ 1` be a finite nilpotent group such that every prime
dividing `|G|` is greater than the number of primes dividing `|G|`, and let `T` be a generating set of
`G`. The following are equivalent:
1. the elements of `T` all lie in one coset of a proper normal subgroup of `G`;
2. the normal closure of the set of all `a * b⁻¹` with `a`, `b` in `T` is not `G`;
3. for some prime `p` there is a homomorphism `f` from `G` to `Z_p` with `f s = 1` for all `s` in `T`
   (`Z_p` is additive and `1` is its generator, hence `Multiplicative` and `ofAdd`). -/
theorem lem_coset {G : Type*} [Group G] [Finite G] [Nontrivial G] [Group.IsNilpotent G]
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → (Nat.card G).primeFactors.card < p)
    (T : Set G) (hT : Subgroup.closure T = ⊤) :
    List.TFAE [
      ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧ ∃ g : G, T ⊆ g • (N : Set G),
      Subgroup.normalClosure {d : G | ∃ a ∈ T, ∃ b ∈ T, d = a * b⁻¹} ≠ ⊤,
      ∃ p : ℕ, p.Prime ∧ ∃ f : G →* Multiplicative (ZMod p),
        ∀ s ∈ T, f s = Multiplicative.ofAdd 1] := by
  have hne : T.Nonempty := by
    rcases T.eq_empty_or_nonempty with h | h
    · rw [h, Subgroup.closure_empty] at hT
      exact absurd hT bot_ne_top
    · exact h
  obtain ⟨t, ht⟩ := hne
  tfae_have 1 → 2 := by
    rintro ⟨N, hN, hNt, g, hg⟩ htop
    apply hNt
    rw [eq_top_iff, ← htop]
    apply Subgroup.normalClosure_le_normal
    rintro d ⟨a, ha, b, hb, rfl⟩
    obtain ⟨n, hn, rfl⟩ := Set.mem_smul_set.mp (hg ha)
    obtain ⟨m, hm, rfl⟩ := Set.mem_smul_set.mp (hg hb)
    have h := hN.conj_mem (n * m⁻¹) (N.mul_mem hn (N.inv_mem hm)) g
    have e : g • n * (g • m)⁻¹ = g * (n * m⁻¹) * g⁻¹ := by
      simp only [smul_eq_mul]
      group
    rw [e]
    exact h
  tfae_have 2 → 3 := by
    intro hN
    set N := Subgroup.normalClosure {d : G | ∃ a ∈ T, ∃ b ∈ T, d = a * b⁻¹} with hNdef
    have himg : ∀ s ∈ T, QuotientGroup.mk' N s = QuotientGroup.mk' N t := by
      intro s hs
      have h : s * t⁻¹ ∈ N := Subgroup.subset_normalClosure ⟨s, hs, t, ht, rfl⟩
      have h1 : QuotientGroup.mk' N (s * t⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr h
      rwa [map_mul, map_inv, mul_inv_eq_one] at h1
    have hgen : ∀ x : G ⧸ N, x ∈ Subgroup.zpowers (QuotientGroup.mk' N t) := by
      have hle : Subgroup.closure T ≤
          (Subgroup.zpowers (QuotientGroup.mk' N t)).comap (QuotientGroup.mk' N) := by
        rw [Subgroup.closure_le]
        intro s hs
        change QuotientGroup.mk' N s ∈ Subgroup.zpowers (QuotientGroup.mk' N t)
        rw [himg s hs]
        exact Subgroup.mem_zpowers _
      intro x
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N x
      exact hle (hT ▸ Subgroup.mem_top y)
    have hord : orderOf (QuotientGroup.mk' N t) ≠ 1 := by
      intro h
      rw [orderOf_eq_one_iff] at h
      apply hN
      rw [eq_top_iff]
      intro y _
      have hy := hgen (QuotientGroup.mk' N y)
      rw [h, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hy
      exact (QuotientGroup.eq_one_iff y).mp hy
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hord
    have hdvd' : orderOf (Multiplicative.ofAdd (1 : ZMod p)) ∣
        orderOf (QuotientGroup.mk' N t) := by
      rwa [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    refine ⟨p, hp, (monoidHomOfForallMemZpowers hgen hdvd').comp (QuotientGroup.mk' N), ?_⟩
    intro s hs
    rw [MonoidHom.comp_apply, himg s hs]
    exact monoidHomOfForallMemZpowers_apply_gen hgen hdvd'
  tfae_have 3 → 1 := by
    rintro ⟨p, hp, f, hf⟩
    haveI : Fact p.Prime := ⟨hp⟩
    refine ⟨f.ker, inferInstance, ?_, t, ?_⟩
    · intro h
      have h1 : f t = 1 := by
        rw [← MonoidHom.mem_ker, h]
        exact Subgroup.mem_top t
      rw [hf t ht] at h1
      exact one_ne_zero (ofAdd_eq_one.mp h1)
    · intro s hs
      refine Set.mem_smul_set.mpr ⟨t⁻¹ * s, ?_, ?_⟩
      · change f (t⁻¹ * s) = 1
        rw [map_mul, map_inv, hf s hs, hf t ht, inv_mul_cancel]
      · rw [smul_eq_mul, mul_inv_cancel_left]
  tfae_finish

end NilpotentDirectedCycles
