import Mathlib.Logic.Relation
import NilpotentDirectedCycles.Defs.Gamma
import NilpotentDirectedCycles.Defs.Reserved
import NilpotentDirectedCycles.Proofs.LemDifferences
import NilpotentDirectedCycles.Proofs.LemGamma
import NilpotentDirectedCycles.Proofs.LemPGroup
import NilpotentDirectedCycles.Support.LiftOfHam

/-! Case I of the proof of Proposition 6: for some `p` the `v_e` do not span `V_p`. -/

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
