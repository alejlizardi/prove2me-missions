import NilpotentDirectedCycles.Defs.Gamma
import NilpotentDirectedCycles.Defs.Reserved
import NilpotentDirectedCycles.Proofs.LemChoice
import NilpotentDirectedCycles.Proofs.LemGamma
import NilpotentDirectedCycles.Support.CaseTwoCycle

/-! Case II of the proof of Proposition 6: the Hamiltonian cycle of the quotient. -/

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
