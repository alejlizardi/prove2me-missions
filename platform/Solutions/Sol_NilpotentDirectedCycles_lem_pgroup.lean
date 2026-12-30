import Definitions.Def_NilpotentDirectedCycles_FrattiniQuot
import Definitions.Def_NilpotentDirectedCycles_HamCycle
import Definitions.Def_NilpotentDirectedCycles_Layered
import Definitions.Def_NilpotentDirectedCycles_Lift
import Theorems.Thm_NilpotentDirectedCycles_lem_1
import Theorems.Thm_NilpotentDirectedCycles_lem_2
import Theorems.Thm_NilpotentDirectedCycles_lem_conn
import Theorems.Thm_NilpotentDirectedCycles_lem_singleton
import Mathlib.GroupTheory.PGroup
import Mathlib.Logic.Relation
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Group
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.GroupTheory.Rank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

section

namespace NilpotentDirectedCycles

/-- A Hamiltonian cycle is carried over by a bijection of the vertices that maps arcs to arcs. -/
theorem HasHamCycle.of_bijective {V W : Type*} [Finite V] [Finite W] {D : Digraph V} {E : Digraph W}
    (f : V → W) (hf : Function.Bijective f) (hadj : ∀ u v, D.Adj u v → E.Adj (f u) (f v))
    (h : HasHamCycle D) : HasHamCycle E := by
  obtain ⟨c, hc, hstep⟩ := h
  unfold HasHamCycle
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  exact ⟨f ∘ c, hf.comp hc, fun i => hadj _ _ (hstep i)⟩

end NilpotentDirectedCycles

end

section

namespace NilpotentDirectedCycles

open scoped Pointwise

/-- The product set `A 0 * ⋯ * A (n - 1)` of the first `n` layers, indices read modulo `m`. -/
def layerProd {K : Type*} [Group K] {m : ℕ} (A : ZMod m → Set K) (n : ℕ) : Set K :=
  ((List.range n).map fun i => A (i : ZMod m)).prod

theorem layerProd_zero {K : Type*} [Group K] {m : ℕ} (A : ZMod m → Set K) :
    layerProd A 0 = 1 := by
  simp [layerProd]

theorem layerProd_succ {K : Type*} [Group K] {m : ℕ} (A : ZMod m → Set K) (n : ℕ) :
    layerProd A (n + 1) = layerProd A n * A (n : ZMod m) := by
  simp [layerProd, List.range_succ]

end NilpotentDirectedCycles

end

section

namespace NilpotentDirectedCycles

open scoped Pointwise

/-- A product of singletons is the singleton of the product. -/
theorem prod_map_singleton {ι K : Type*} [Group K] (f : ι → Set K) (g : ι → K)
    (h : ∀ i, f i = {g i}) (l : List ι) : (l.map f).prod = {(l.map g).prod} := by
  induction l with
  | nil => exact Set.singleton_one.symm
  | cons i l ih => rw [List.map_cons, List.prod_cons, ih, h, Set.singleton_mul_singleton,
      List.map_cons, List.prod_cons]

end NilpotentDirectedCycles

end

section

namespace NilpotentDirectedCycles

/-- A surjective homomorphism onto a vector space over `F_p` maps generators to a spanning set. -/
theorem span_image_of_closure {p : ℕ} {G V : Type*} [Group G] [CommGroup V]
    [Module (ZMod p) (Additive V)] (φ : G →* V) (hφ : Function.Surjective φ) (T : Set G)
    (hT : Subgroup.closure T = ⊤) :
    ⊤ ≤ Submodule.span (ZMod p) (Set.range fun t : T => Additive.ofMul (φ t)) := by
  intro v _
  obtain ⟨g, hg⟩ := hφ v.toMul
  have hv : v = Additive.ofMul (φ g) := by rw [hg]; rfl
  rw [hv]
  have hmem : g ∈ Subgroup.closure T := by rw [hT]; trivial
  clear hv hg
  induction hmem using Subgroup.closure_induction with
  | mem x hx => exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  | one => rw [map_one]; exact Submodule.zero_mem _
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact Submodule.add_mem _ hx hy
  | inv x _ hx => rw [map_inv]; exact Submodule.neg_mem _ hx

/-- If a subgroup has elements over a spanning family of a vector space over `F_p`, it maps onto the
space. -/
theorem exists_mem_of_span {p : ℕ} {ι G V : Type*} [Group G] [CommGroup V]
    [Module (ZMod p) (Additive V)] (φ : G →* V) (S : Subgroup G) (v : ι → Additive V)
    (hv : Submodule.span (ZMod p) (Set.range v) = ⊤)
    (hS : ∀ i, ∃ s ∈ S, φ s = (v i).toMul) (x : V) : ∃ s ∈ S, φ s = x := by
  have h : Submodule.span (ZMod p) (Set.range v) ≤
      AddSubgroup.toZModSubmodule p (Subgroup.toAddSubgroup (S.map φ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hS i
  rw [hv] at h
  exact h (x := Additive.ofMul x) trivial

/-- A subgroup of a finite product of groups of pairwise different prime exponents that maps onto every
factor is the whole product. -/
theorem eq_top_of_forall_proj {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℕ)
    (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q) {V : ι → Type*} [∀ i, CommGroup (V i)]
    (hexp : ∀ i (x : V i), x ^ q i = 1) (S : Subgroup (∀ i, V i))
    (hS : ∀ i (x : V i), ∃ s ∈ S, s i = x) : S = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  rw [← Finset.univ_prod_mulSingle v]
  refine Subgroup.prod_mem _ fun i _ => ?_
  obtain ⟨s, hs, hsi⟩ := hS i (v i)
  have hc : Nat.Coprime (∏ j ∈ Finset.univ.erase i, q j) (q i) :=
    Nat.Coprime.prod_left fun j hj => (Nat.coprime_primes (hq j) (hq i)).mpr
      fun h => (Finset.mem_erase.mp hj).1 (hinj h)
  obtain ⟨m, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc (hq i).one_lt
  have h : Pi.mulSingle i (v i) = s ^ ((∏ j ∈ Finset.univ.erase i, q j) * m) := by
    funext j
    rw [Pi.pow_apply]
    by_cases hj : j = i
    · subst hj
      rw [Pi.mulSingle_eq_same, hsi, ← Nat.mod_add_div (_ * m) (q j), hm.2, pow_add, pow_mul, hexp]
      simp
    · rw [Pi.mulSingle_eq_of_ne hj]
      obtain ⟨c, hc⟩ := (Finset.dvd_prod_of_mem q
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).mul_right m
      rw [hc, pow_mul, hexp, one_pow]
  rw [h]
  exact S.pow_mem hs _

end NilpotentDirectedCycles

end

section

namespace NilpotentDirectedCycles

/-- For a finite nilpotent group there are surjections `φ p` onto the spaces `V_p`, such that a subgroup
that maps onto every `V_p` is the whole group. -/
theorem exists_proj_frattini {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    [∀ p : (Nat.card G).primeFactors, Fact (p : ℕ).Prime]
    (P : ∀ p : (Nat.card G).primeFactors, Sylow p G) :
    ∃ φ : ∀ p, G →* SylowFrattiniQuot (P p), (∀ p, Function.Surjective (φ p)) ∧
      (∀ v : (∀ p, SylowFrattiniQuot (P p)), ∃ g, ∀ p, φ p g = v p) ∧
      ∀ S : Subgroup G, (∀ p (x : SylowFrattiniQuot (P p)), ∃ s ∈ S, φ p s = x) → S = ⊤ := by
  classical
  obtain ⟨e, -⟩ := frattiniQuot_decomp P
  let θ : G →* (∀ p, SylowFrattiniQuot (P p)) :=
    e.toMonoidHom.comp (QuotientGroup.mk' (frattini G))
  have hθ : Function.Surjective θ := e.surjective.comp (QuotientGroup.mk'_surjective _)
  refine ⟨fun p => (Pi.evalMonoidHom _ p).comp θ, fun p => (Function.surjective_eval p).comp hθ,
    fun v => (hθ v).imp fun g hg p => congrFun hg p, fun S hS => ?_⟩
  have htop : S.map θ = ⊤ := by
    refine eq_top_of_forall_proj (fun p : (Nat.card G).primeFactors => (p : ℕ))
      (fun p => Fact.out) Subtype.val_injective (fun p x => ?_) _ fun p x => ?_
    · induction x using QuotientGroup.induction_on with | _ x
      exact (QuotientGroup.eq_one_iff _).mpr (mem_frattini_of_isPGroup (P p).2 x x).2
    · obtain ⟨s, hs, h⟩ := hS p x
      exact ⟨θ s, Subgroup.mem_map_of_mem _ hs, h⟩
  refine frattini_nongenerating (eq_top_iff.mpr fun g _ => ?_)
  have hg : θ g ∈ S.map θ := by rw [htop]; trivial
  obtain ⟨s, hs, h⟩ := Subgroup.mem_map.mp hg
  have h1 : (s : G ⧸ frattini G) = g := e.injective h
  have h2 := Subgroup.mul_mem_sup hs (QuotientGroup.eq.mp h1)
  simpa using h2

/-- If a generating set of `G` has at most `dim V` elements, `V` a space over `F_p` onto which `G` maps,
then some homomorphism from `G` to `Z_p` is `1` on all of them. -/
theorem exists_hom_of_card_le {p : ℕ} [Fact p.Prime] {G V : Type*} [Group G] [Finite G]
    [CommGroup V] [Module (ZMod p) (Additive V)] (φ : G →* V) (hφ : Function.Surjective φ)
    (T : Set G) (hT : Subgroup.closure T = ⊤)
    (hcard : T.ncard ≤ Module.finrank (ZMod p) (Additive V)) :
    ∃ f : G →* Multiplicative (ZMod p), ∀ s ∈ T, f s = Multiplicative.ofAdd 1 := by
  have := Fintype.ofFinite T
  have hspan := span_image_of_closure (p := p) φ hφ T hT
  have hli := linearIndependent_of_top_le_span_of_card_le_finrank hspan
    (by rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
  let b := Module.Basis.mk hli hspan
  let l : Additive V →ₗ[ZMod p] ZMod p := b.constr ℕ fun _ => 1
  refine ⟨(AddMonoidHom.toMultiplicativeRight l.toAddMonoidHom).comp φ, fun s hs => ?_⟩
  have h : l (b ⟨s, hs⟩) = 1 := b.constr_basis ℕ _ _
  rw [Module.Basis.mk_apply] at h
  exact congrArg Multiplicative.ofAdd h

end NilpotentDirectedCycles

end

section

namespace NilpotentDirectedCycles

universe u

/-- A generating set of a finite `q`-group `K ≠ 1` contains a generating set on which some homomorphism
from `K` to a group `Z_p`, `p` a prime, is constantly `1`. -/
theorem exists_subset_hom_of_isPGroup {q : ℕ} [Fact q.Prime] {K : Type*} [Group K] [Finite K]
    [Nontrivial K] (hK : IsPGroup q K) (T : Set K) (hT : Subgroup.closure T = ⊤) :
    ∃ B ⊆ T, Subgroup.closure B = ⊤ ∧ ∃ p : ℕ, p.Prime ∧ ∃ f : K →* Multiplicative (ZMod p),
      ∀ s ∈ B, f s = Multiplicative.ofAdd 1 := by
  classical
  have hnil : Group.IsNilpotent K := hK.isNilpotent
  have : ∀ p : (Nat.card K).primeFactors, Fact (p : ℕ).Prime :=
    fun p => ⟨Nat.prime_of_mem_primeFactors p.2⟩
  let P : ∀ p : (Nat.card K).primeFactors, Sylow p K := fun p => default
  obtain ⟨φ, hs, -, hφ⟩ := exists_proj_frattini P
  have hq : ∀ p : (Nat.card K).primeFactors, (p : ℕ) = q := by
    intro p
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hK
    have h := (Nat.dvd_of_mem_primeFactors p.2).trans (dvd_of_eq hn)
    exact (Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp
      ((Fact.out : (p : ℕ).Prime).dvd_of_dvd_pow h)
  obtain ⟨p0, hp0⟩ := Nat.nonempty_primeFactors.mpr (Finite.one_lt_card (α := K))
  let p : (Nat.card K).primeFactors := ⟨p0, hp0⟩
  have hspan := span_image_of_closure (p := p) (φ p) (hs p) T hT
  obtain ⟨b, hbT, hbs, hbi⟩ := exists_linearIndependent (ZMod p)
    (Set.range fun t : T => Additive.ofMul (φ p t))
  have hbtop : Submodule.span (ZMod p) (Set.range (Subtype.val : b → _)) = ⊤ := by
    rw [Subtype.range_coe, hbs]; exact top_le_iff.mp hspan
  choose g hg using fun x : b => hbT x.2
  have hB : Subgroup.closure (Set.range fun x : b => (g x : K)) = ⊤ := by
    refine hφ _ fun p' x => ?_
    obtain rfl : p' = p := Subtype.ext ((hq p').trans (hq p).symm)
    exact exists_mem_of_span (φ p) _ (Subtype.val : b → _) hbtop
      (fun i => ⟨g i, Subgroup.subset_closure (Set.mem_range_self i), congrArg Additive.toMul (hg i)⟩) x
  refine ⟨_, ?_, hB, p, Fact.out, exists_hom_of_card_le (φ p) (hs p) _ hB ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (g x).2
  · have : Finite (Additive (SylowFrattiniQuot (P p))) :=
      inferInstanceAs (Finite (SylowFrattiniQuot (P p)))
    have := Fintype.ofFinite b
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hbi hbtop.ge), ← Nat.card_eq_fintype_card,
      ← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans_eq (Set.ncard_univ _)

/-- Case (i) of Lemma 3: the differences of one layer have a normal closure `H` with `H ≠ 1` and
`H ≠ K`, and the lemma is known for the `q`-groups that are smaller than `K`. -/
theorem lem_pgroup_step {q : ℕ} [Fact q.Prime] {K : Type u} [Group K] [Finite K] (hK : IsPGroup q K)
    (ih : ∀ (Q : Type u) [Group Q] [Finite Q], IsPGroup q Q → Nat.card Q < Nat.card K →
      ∀ (n : ℕ) [NeZero n] (B : ZMod n → Set Q), (∀ i, (B i).Nonempty) →
        (∀ x y, Relation.ReflTransGen (layeredDigraph B).Adj x y) → HasHamCycle (layeredDigraph B))
    {m : ℕ} [NeZero m] (A : ZMod m → Set K) (hA : ∀ i, (A i).Nonempty)
    (hconn : ∀ x y, Relation.ReflTransGen (layeredDigraph A).Adj x y) (i₀ : ZMod m)
    (hbot : Subgroup.normalClosure (layerDifferences A i₀) ≠ ⊥)
    (htop : Subgroup.normalClosure (layerDifferences A i₀) ≠ ⊤) :
    HasHamCycle (layeredDigraph A) := by
  have hnil : Group.IsNilpotent K := hK.isNilpotent
  obtain ⟨H, hH⟩ : ∃ H, H = Subgroup.normalClosure (layerDifferences A i₀) := ⟨_, rfl⟩
  rw [← hH] at hbot htop
  have hN : H.Normal := by rw [hH]; infer_instance
  have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup H
  have hH1 : 1 < Nat.card H := (Subgroup.one_lt_card_iff_ne_bot H).mpr hbot
  have hHK : Nat.card H < Nat.card K :=
    lt_of_le_of_ne (Subgroup.card_le_card_group H) fun h => htop (Subgroup.eq_top_of_card_eq H h)
  have hQK : Nat.card (K ⧸ H) < Nat.card K := by
    rw [hcard]; exact lt_mul_of_one_lt_right Nat.card_pos hH1
  have hquot : HasHamCycle (layeredDigraph (layersMod A H)) := by
    refine ih (K ⧸ H) (hK.to_quotient H) hQK m _ (fun i => (hA i).image _) ?_
    rintro ⟨i, x⟩ ⟨j, y⟩
    induction x using QuotientGroup.induction_on with | _ x
    induction y using QuotientGroup.induction_on with | _ y
    refine Relation.ReflTransGen.lift (fun z : ZMod m × K => (z.1, (z.2 : K ⧸ H))) ?_ _ _
      (hconn (i, x) (j, y))
    rintro ⟨a, u⟩ ⟨b, v⟩ ⟨h1, c, hc, h2⟩
    exact ⟨h1, _, ⟨c, hc, rfl⟩, congrArg (fun k : K => (k : K ⧸ H)) h2⟩
  unfold HasHamCycle at hquot
  rw [Nat.card_prod, Nat.card_zmod] at hquot
  obtain ⟨c, hc, hadj⟩ := hquot
  choose rep hrep using fun n => QuotientGroup.mk_surjective (c n).2
  have hlab : ∀ n, ∃ a ∈ A (c n).1, (c (n + 1)).2 = (c n).2 * (a : K ⧸ H) := by
    intro n
    obtain ⟨-, _, ⟨a, ha, rfl⟩, h⟩ := hadj n
    exact ⟨a, ha, h⟩
  choose lab hlabA hlabs using hlab
  have hpair : (fun n => ((c n).1, (rep n : K ⧸ H))) = c := funext fun n => Prod.ext rfl (hrep n)
  let d : LiftData A A H :=
    { nonempty := hA
      subset := fun _ => subset_rfl
      idx := fun n => (c n).1
      rep := rep
      lab := lab
      bijective := by rw [hpair]; exact hc
      adj := fun n => by rw [hrep, hrep]; exact hadj n
      lab_mem := hlabA
      rep_succ := fun n => by rw [hrep, hrep]; exact hlabs n }
  refine (lem_1 A A hA H d).2 (ih H (hK.to_subgroup H) hHK _ d.liftLabels ?_ ?_)
  · intro n
    have h : (d.rep n * d.lab n * (d.rep (n + 1))⁻¹) ∈ (fun h : H => (h : K)) '' d.liftLabels n := by
      rw [d.coe_liftLabels n]
      exact ⟨d.lab n, d.lab_mem n, rfl, rfl⟩
    obtain ⟨h, hh, -⟩ := h
    exact ⟨h, hh⟩
  · refine (lem_2 A A hA H d {i₀} ?_ ?_).2
    · rintro i rfl a ha b hb
      have h : a * b⁻¹ ∈ H := by
        rw [hH]; exact Subgroup.subset_normalClosure ⟨a, ha, b, hb, rfl⟩
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h
      exact mul_inv_eq_one.mp h
    · rw [hH]
      congr 1
      ext g
      simp

/-- If no layer has a difference other than `1`, a strongly connected `L(K; A)` has a directed
Hamiltonian cycle: all layers are singletons. -/
theorem hasHamCycle_of_differences_eq_bot {K : Type u} [Group K] [Finite K] {m : ℕ} [NeZero m]
    (A : ZMod m → Set K) (hA : ∀ i, (A i).Nonempty)
    (hconn : ∀ x y, Relation.ReflTransGen (layeredDigraph A).Adj x y)
    (h : ∀ i, Subgroup.normalClosure (layerDifferences A i) = ⊥) :
    HasHamCycle (layeredDigraph A) := by
  choose a ha using hA
  have hs : ∀ i, A i = {a i} := by
    intro i
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨ha i, fun b hb => ?_⟩
    have h1 : b * (a i)⁻¹ ∈ Subgroup.normalClosure (layerDifferences A i) :=
      Subgroup.subset_normalClosure ⟨b, hb, a i, ha i, rfl⟩
    rw [h i, Subgroup.mem_bot] at h1
    exact mul_inv_eq_one.mp h1
  have h2 := (lem_conn A fun i => ⟨a i, ha i⟩).mp hconn
  rw [prod_map_singleton _ _ (fun _ => hs _) _] at h2
  exact (lem_singleton A a hs).mpr h2

/-- If all layers but layer `i₀` are the singletons `{a i}`, the product of all layers is
`u * B * w`, where `B` is layer `i₀` and `u`, `w` do not depend on `B`. -/
theorem exists_layerProd_update {K : Type u} [Group K] {m : ℕ} [NeZero m] (a : ZMod m → K)
    (i₀ : ZMod m) : ∃ u w : K, ∀ B : Set K,
      layerProd (Function.update (fun i => ({a i} : Set K)) i₀ B) m = (fun b => u * b * w) '' B := by
  have key : ∀ n ≤ m, (n ≤ i₀.val → ∃ u : K, ∀ B : Set K,
        layerProd (Function.update (fun i => ({a i} : Set K)) i₀ B) n = {u}) ∧
      (i₀.val < n → ∃ u w : K, ∀ B : Set K,
        layerProd (Function.update (fun i => ({a i} : Set K)) i₀ B) n =
          (fun b => u * b * w) '' B) := by
    intro n
    induction n with
    | zero =>
      exact fun _ => ⟨fun _ => ⟨1, fun B => by rw [layerProd_zero, Set.singleton_one]⟩,
        fun h => absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hval : ((n : ZMod m)).val = n := ZMod.val_natCast_of_lt (by omega)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨u, hu⟩ := h1 (by omega)
        have hne : (n : ZMod m) ≠ i₀ := by
          intro e
          rw [← e, hval] at h
          omega
        exact ⟨u * a n, fun B => by
          rw [layerProd_succ, hu, Function.update_of_ne hne, Set.singleton_mul_singleton]⟩
      · rcases Nat.lt_or_ge i₀.val n with hlt | hge
        · obtain ⟨u, w, hu⟩ := h2 hlt
          have hne : (n : ZMod m) ≠ i₀ := by
            intro e
            rw [← e, hval] at hlt
            omega
          refine ⟨u, w * a n, fun B => ?_⟩
          rw [layerProd_succ, hu, Function.update_of_ne hne, Set.mul_singleton, Set.image_image]
          simp only [mul_assoc]
        · obtain ⟨u, hu⟩ := h1 hge
          have he : (n : ZMod m) = i₀ := by
            have : i₀.val = n := by omega
            rw [← this, ZMod.natCast_zmod_val]
          refine ⟨u, 1, fun B => ?_⟩
          rw [layerProd_succ, hu, he, Function.update_self, Set.singleton_mul]
          simp only [mul_one]
  exact (key m le_rfl).2 (ZMod.val_lt i₀)

/-- A subset of a finite `q`-group that contains elements with normal closure `K` in the subgroup it
generates is a generating set. -/
theorem closure_eq_top_of_normalClosure {q : ℕ} [Fact q.Prime] {K : Type u} [Group K] [Finite K]
    (hK : IsPGroup q K) (D : Set K) (hD : Subgroup.normalClosure D = ⊤) (S : Subgroup K)
    (hS : D ⊆ S) : S = ⊤ := by
  have hnil : Group.IsNilpotent K := hK.isNilpotent
  rcases eq_top_or_exists_le_coatom S with h | ⟨M, hM, hSM⟩
  · exact h
  · have hN : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
      Group.normalizerCondition_of_isNilpotent hM
    have h : Subgroup.normalClosure D ≤ M := Subgroup.normalClosure_le_normal (hS.trans hSM)
    rw [hD] at h
    exact absurd (top_le_iff.mp h) hM.1

/-- Case (ii) of Lemma 3: if the differences of layer `i₀` have normal closure `K ≠ 1`, there are
non-empty subsets of the layers that still give a strongly connected digraph, in which all layers but
`i₀` are singletons and the differences of layer `i₀` have a normal closure `≠ K`. -/
theorem exists_sublayers {q : ℕ} [Fact q.Prime] {K : Type u} [Group K] [Finite K] [Nontrivial K]
    (hK : IsPGroup q K) {m : ℕ} [NeZero m] (A : ZMod m → Set K) (hA : ∀ i, (A i).Nonempty)
    (i₀ : ZMod m) (htop : Subgroup.normalClosure (layerDifferences A i₀) = ⊤) :
    ∃ B : ZMod m → Set K, (∀ i, B i ⊆ A i) ∧ (∀ i, (B i).Nonempty) ∧
      (∀ x y, Relation.ReflTransGen (layeredDigraph B).Adj x y) ∧
      (∀ i ≠ i₀, Subgroup.normalClosure (layerDifferences B i) = ⊥) ∧
      Subgroup.normalClosure (layerDifferences B i₀) ≠ ⊤ := by
  choose a ha using hA
  obtain ⟨u, w, huw⟩ := exists_layerProd_update a i₀
  have hT : Subgroup.closure ((fun b => b * (w * u)) '' A i₀) = ⊤ := by
    refine closure_eq_top_of_normalClosure hK _ htop _ ?_
    rintro _ ⟨b, hb, c, hc, rfl⟩
    have h := mul_mem (Subgroup.subset_closure (Set.mem_image_of_mem (fun b => b * (w * u)) hb))
      (inv_mem (Subgroup.subset_closure (Set.mem_image_of_mem (fun b => b * (w * u)) hc)))
    simpa [mul_assoc] using h
  obtain ⟨T, hTA, hTtop, p, hp, f, hf⟩ := exists_subset_hom_of_isPGroup hK _ hT
  obtain ⟨B, hBA, rfl⟩ := Set.subset_image_iff.mp hTA
  have hBne : B.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    rw [Set.image_empty, Subgroup.closure_empty] at hTtop
    exact bot_ne_top hTtop
  have hne : ∀ i, (Function.update (fun i => ({a i} : Set K)) i₀ B i).Nonempty := by
    intro i
    by_cases h : i = i₀
    · subst h; rwa [Function.update_self]
    · rw [Function.update_of_ne h]; exact Set.singleton_nonempty _
  refine ⟨Function.update (fun i => ({a i} : Set K)) i₀ B, fun i => ?_, hne, ?_, ?_, ?_⟩
  · by_cases h : i = i₀
    · subst h; rwa [Function.update_self]
    · rw [Function.update_of_ne h]; exact Set.singleton_subset_iff.mpr (ha i)
  · refine (lem_conn _ hne).mpr ?_
    change Subgroup.closure (layerProd _ m) = ⊤
    have himg : (fun b => u * b * w) '' B =
        (MulAut.conj u).toMonoidHom '' ((fun b => b * (w * u)) '' B) := by
      rw [Set.image_image]
      refine Set.image_congr fun b _ => ?_
      simp [mul_assoc]
    rw [huw, himg, ← MonoidHom.map_closure, hTtop]
    exact Subgroup.map_top_of_surjective _ (MulAut.conj u).surjective
  · intro i hi
    refine le_bot_iff.mp (Subgroup.normalClosure_le_normal ?_)
    rintro _ ⟨b, hb, c, hc, rfl⟩
    rw [Function.update_of_ne hi, Set.mem_singleton_iff] at hb hc
    rw [hb, hc, mul_inv_cancel]; exact one_mem _
  · intro h
    have hle : Subgroup.normalClosure
        (layerDifferences (Function.update (fun i => ({a i} : Set K)) i₀ B) i₀) ≤ f.ker := by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨b, hb, c, hc, rfl⟩
      rw [Function.update_self] at hb hc
      have h1 := hf _ (Set.mem_image_of_mem _ hb)
      have h2 := hf _ (Set.mem_image_of_mem _ hc)
      have h3 : b * c⁻¹ = b * (w * u) * (c * (w * u))⁻¹ := by group
      rw [SetLike.mem_coe, MonoidHom.mem_ker, h3, map_mul, map_inv, h1, h2, mul_inv_cancel]
    rw [h] at hle
    obtain ⟨b, hb⟩ := hBne
    have h1 := hf _ (Set.mem_image_of_mem _ hb)
    rw [MonoidHom.mem_ker.mp (hle (Subgroup.mem_top _))] at h1
    have : Fact p.Prime := ⟨hp⟩
    exact zero_ne_one (α := ZMod p) (congrArg Multiplicative.toAdd h1)

/-- A Hamiltonian cycle of `L(K; B)` is one of `L(K; A)` if every `B i` is a subset of `A i`. -/
theorem HasHamCycle.mono_layers {K : Type u} [Group K] [Finite K] {m : ℕ} [NeZero m]
    {A B : ZMod m → Set K} (hBA : ∀ i, B i ⊆ A i) (h : HasHamCycle (layeredDigraph B)) :
    HasHamCycle (layeredDigraph A) := by
  refine HasHamCycle.of_bijective id Function.bijective_id ?_ h
  rintro x y ⟨h1, b, hb, h2⟩
  exact ⟨h1, b, hBA x.1 hb, h2⟩

end NilpotentDirectedCycles

end

section

open NilpotentDirectedCycles
universe u

theorem solution {q : ℕ} [Fact q.Prime] {K : Type*} [Group K] [Finite K] (hK : IsPGroup q K)
    {m : ℕ} [NeZero m] (A : ZMod m → Set K) (hA : ∀ i, (A i).Nonempty)
    (hconn : ∀ x y, Relation.ReflTransGen (layeredDigraph A).Adj x y) :
    HasHamCycle (layeredDigraph A) := by
  induction hc : Nat.card K using Nat.strong_induction_on generalizing K m with
  | _ c ih =>
    subst hc
    have step := @lem_pgroup_step q _ K _ _ hK
      (fun Q _ _ hQ hlt n _ B hB hBc => ih _ hlt hQ B hB hBc rfl) m _
    by_cases hall : ∀ i, Subgroup.normalClosure (layerDifferences A i) = ⊥
    · exact hasHamCycle_of_differences_eq_bot A hA hconn hall
    · obtain ⟨i₀, hbot⟩ := not_forall.mp hall
      by_cases htop : Subgroup.normalClosure (layerDifferences A i₀) = ⊤
      · have hnt : Nontrivial K := by
          by_contra h
          rw [not_nontrivial_iff_subsingleton] at h
          exact hbot (Subsingleton.elim _ _)
        obtain ⟨B, hBA, hB, hBc, hBs, hBt⟩ := exists_sublayers hK A hA i₀ htop
        refine HasHamCycle.mono_layers hBA ?_
        by_cases hBb : Subgroup.normalClosure (layerDifferences B i₀) = ⊥
        · refine hasHamCycle_of_differences_eq_bot B hB hBc fun i => ?_
          by_cases h : i = i₀
          · rw [h]; exact hBb
          · exact hBs i h
        · exact step B hB hBc i₀ hBb hBt
      · exact step A hA hconn i₀ hbot htop

end
