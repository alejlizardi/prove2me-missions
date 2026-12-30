import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import NilpotentDirectedCycles.Support.RankBasis

/-! A generating set of minimum size in a finite nilpotent group is sent to `1` by a homomorphism onto
some `Z_p`. -/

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

/-- The minimum number of generators of a finite nilpotent group `G ≠ 1` is at most the dimension of
`V_p` for some prime `p`. -/
theorem exists_rank_le_finrank {G : Type*} [Group G] [Finite G] [Nontrivial G]
    [∀ p : (Nat.card G).primeFactors, Fact (p : ℕ).Prime]
    (P : ∀ p : (Nat.card G).primeFactors, Sylow p G)
    (φ : ∀ p, G →* SylowFrattiniQuot (P p)) (hφ : ∀ S : Subgroup G,
      (∀ p (x : SylowFrattiniQuot (P p)), ∃ s ∈ S, φ p s = x) → S = ⊤)
    (hjoint : ∀ v : (∀ p, SylowFrattiniQuot (P p)), ∃ g, ∀ p, φ p g = v p) :
    ∃ p : (Nat.card G).primeFactors,
      Group.rank G ≤ Module.finrank (ZMod p) (Additive (SylowFrattiniQuot (P p))) := by
  classical
  have hne : Nonempty (Nat.card G).primeFactors := by
    obtain ⟨q, hq⟩ := Nat.nonempty_primeFactors.mpr (Finite.one_lt_card (α := G))
    exact ⟨⟨q, hq⟩⟩
  obtain ⟨p, hp⟩ := Finite.exists_max fun p : (Nat.card G).primeFactors =>
    Module.finrank (ZMod p) (Additive (SylowFrattiniQuot (P p)))
  refine ⟨p, ?_⟩
  set R := Module.finrank (ZMod p) (Additive (SylowFrattiniQuot (P p)))
  let v : ∀ q, Fin R → Additive (SylowFrattiniQuot (P q)) := fun q i =>
    if h : (i : ℕ) < Module.finrank (ZMod q) (Additive (SylowFrattiniQuot (P q))) then
      Module.finBasis (ZMod q) (Additive (SylowFrattiniQuot (P q))) ⟨i, h⟩ else 0
  have hv : ∀ q : (Nat.card G).primeFactors, Submodule.span (ZMod q) (Set.range (v q)) = ⊤ := by
    intro q
    rw [eq_top_iff, ← (Module.finBasis (ZMod q) (Additive (SylowFrattiniQuot (P q)))).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i, i.2.trans_le (hp q)⟩, by simp [v]⟩
  choose g hg using fun i : Fin R => hjoint fun q => (v q i).toMul
  have hgen : Subgroup.closure ((Finset.univ.image g : Finset G) : Set G) = ⊤ :=
    hφ _ fun q x => exists_mem_of_span (φ q) _ (v q) (hv q)
      (fun i => ⟨g i, Subgroup.subset_closure (by simp), hg i q⟩) x
  refine (Group.rank_le hgen).trans (Finset.card_image_le.trans ?_)
  simp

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

/-- Let `T` be a generating set of a finite nilpotent group `G ≠ 1` with the minimum number of elements.
Then for some prime `p` a homomorphism from `G` to `Z_p` is `1` on `T`. -/
theorem exists_hom_of_ncard_eq_rank {G : Type*} [Group G] [Finite G] [Nontrivial G]
    [Group.IsNilpotent G] (T : Set G) (hT : Subgroup.closure T = ⊤)
    (hcard : T.ncard = Group.rank G) :
    ∃ p : ℕ, p.Prime ∧ ∃ f : G →* Multiplicative (ZMod p),
      ∀ s ∈ T, f s = Multiplicative.ofAdd 1 := by
  have : ∀ p : (Nat.card G).primeFactors, Fact (p : ℕ).Prime :=
    fun p => ⟨Nat.prime_of_mem_primeFactors p.2⟩
  let P : ∀ p : (Nat.card G).primeFactors, Sylow p G := fun p => default
  obtain ⟨φ, hs, hj, hφ⟩ := exists_proj_frattini P
  obtain ⟨p, hp⟩ := exists_rank_le_finrank P φ hφ hj
  exact ⟨p, Fact.out, exists_hom_of_card_le (φ p) (hs p) T hT (hcard.trans_le hp)⟩

end NilpotentDirectedCycles
