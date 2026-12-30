import Mathlib.GroupTheory.SpecificGroups.Cyclic
import NilpotentDirectedCycles.Defs.Gamma
import NilpotentDirectedCycles.Defs.Reserved

/-! Helpers for Case II of the proof of Proposition 6. -/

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
