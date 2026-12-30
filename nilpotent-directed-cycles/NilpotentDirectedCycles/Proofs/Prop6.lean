import NilpotentDirectedCycles.Defs.HamCycle
import NilpotentDirectedCycles.Defs.Rich
import NilpotentDirectedCycles.Proofs.Lem1
import NilpotentDirectedCycles.Proofs.LemP
import NilpotentDirectedCycles.Proofs.LemPGroup
import NilpotentDirectedCycles.Proofs.LemCaseone
import NilpotentDirectedCycles.Proofs.LemCasetwo

/-! Proposition 6: rich layered digraphs have a directed Hamiltonian cycle. -/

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

/-- Proposition 6. Let `primes` be a finite set of primes, `t` its number of elements, and suppose every
prime in it is greater than `t`. In the source it is the set of primes dividing `|G|`, for the group `G`
of the main theorem on layered digraphs; `G` enters only through this set. Let `K` be a finite nilpotent
group such that every prime dividing `|K|` is in `primes`. Then every rich `L(K; A)` has a directed
Hamiltonian cycle. -/
theorem prop_6 {primes : Finset ℕ} (hprimes : ∀ p ∈ primes, p.Prime)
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

end NilpotentDirectedCycles
