import Mathlib.Data.Set.Card
import Mathlib.Order.Minimal
import NilpotentDirectedCycles.Defs.Gamma
import NilpotentDirectedCycles.Proofs.LemGamma
import NilpotentDirectedCycles.Support.ChoiceParts

/-! Case II of the proof of Proposition 6: the choice of `Γ`. -/

namespace NilpotentDirectedCycles

universe u

/-- A non-empty finite set `D₀` with a property `good`: there is a subset `B` without good members such
that `D₀ \ B` is non-empty, and has one element or only good ones. -/
theorem exists_split (D₀ : Finset ℕ) (h : D₀.Nonempty) (good : ℕ → Prop) :
    ∃ B ⊆ D₀, (∀ p ∈ B, ¬ good p) ∧ (D₀ \ B).Nonempty ∧
      ((D₀ \ B).card = 1 ∨ ∀ p ∈ D₀ \ B, good p) := by
  classical
  by_cases hg : ∃ p ∈ D₀, good p
  · obtain ⟨p, hp, hgp⟩ := hg
    refine ⟨D₀.filter fun p => ¬ good p, Finset.filter_subset _ _,
      fun q hq => (Finset.mem_filter.mp hq).2, ⟨p, ?_⟩, Or.inr fun q hq => ?_⟩
    · exact Finset.mem_sdiff.mpr ⟨hp, fun h => (Finset.mem_filter.mp h).2 hgp⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hq
      by_contra h3
      exact h2 (Finset.mem_filter.mpr ⟨h1, h3⟩)
  · push Not at hg
    obtain ⟨p, hp⟩ := h
    have h1 : D₀ \ D₀.erase p = {p} := Finset.sdiff_erase_self hp
    refine ⟨D₀.erase p, Finset.erase_subset _ _, fun q hq => hg q (Finset.mem_of_mem_erase hq), ?_, ?_⟩
    · rw [h1]; exact Finset.singleton_nonempty p
    · rw [h1]; exact Or.inl (Finset.card_singleton p)

/-- The primes dividing `|K / H(Γ)|` are those with `U_p(Γ) ≠ V_p`. -/
theorem mem_primeFactors_quotient {primes : Finset ℕ} {K : Type u} [Group K] [Finite K]
    [Group.IsNilpotent K] {m : ℕ} [NeZero m] {A : ZMod m → Set K} (d : RichData primes A)
    (Γ : Set (d.VecIndex × d.X)) (p : ℕ) :
    p ∈ (Nat.card (K ⧸ d.gammaSubgroup Γ)).primeFactors ↔ p.Prime ∧ ∃ P : Sylow p K,
      d.gammaSpanPart Γ P ≠ (P : Subgroup K).map (QuotientGroup.mk' (frattini K)) := by
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    have : Fact p.Prime := ⟨hp⟩
    let P : Sylow p K := default
    refine ⟨hp, P, fun h => ?_⟩
    have hle := (((lem_gamma d Γ).2 p P).1).mpr h
    let Q := P.mapSurjective (f := QuotientGroup.mk' (d.gammaSubgroup Γ))
      (QuotientGroup.mk'_surjective _)
    refine Q.ne_bot_of_dvd_card hdvd ?_
    change (P : Subgroup K).map (QuotientGroup.mk' (d.gammaSubgroup Γ)) = ⊥
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact hle
  · rintro ⟨hp, P, hne⟩
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨hp, ?_, Nat.card_pos.ne'⟩
    let Q := P.mapSurjective (f := QuotientGroup.mk' (d.gammaSubgroup Γ))
      (QuotientGroup.mk'_surjective _)
    rcases Q.2.card_eq_or_dvd with h | h
    · exfalso
      apply hne
      refine (((lem_gamma d Γ).2 p P).1).mp ?_
      have h1 : (P : Subgroup K).map (QuotientGroup.mk' (d.gammaSubgroup Γ)) = ⊥ :=
        Subgroup.card_eq_one.mp h
      rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h1
    · exact h.trans (Subgroup.card_subgroup_dvd_card _)

/-- If every `U_p(Γ)` has index `1` or `p` in `V_p`, then `K / H(Γ)` is cyclic. -/
theorem isCyclic_quotient {primes : Finset ℕ} {K : Type u} [Group K] [Finite K]
    [Group.IsNilpotent K] {m : ℕ} [NeZero m] {A : ZMod m → Set K} (d : RichData primes A)
    (Γ : Set (d.VecIndex × d.X))
    (h : ∀ p : ℕ, p.Prime → ∀ P : Sylow p K,
      (d.gammaSpanPart Γ P).relIndex ((P : Subgroup K).map (QuotientGroup.mk' (frattini K))) = 1 ∨
      (d.gammaSpanPart Γ P).relIndex
        ((P : Subgroup K).map (QuotientGroup.mk' (frattini K))) = p) :
    IsCyclic (K ⧸ d.gammaSubgroup Γ) := by
  have hZ : IsZGroup (K ⧸ d.gammaSubgroup Γ) := by
    refine ⟨fun p hp Q => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    let P : Sylow p K := default
    have h1 := (((lem_gamma d Γ).2 p P).2).mpr (h p hp P)
    rw [RichData.sylow_eq (P.mapSurjective (f := QuotientGroup.mk' (d.gammaSubgroup Γ))
      (QuotientGroup.mk'_surjective _)) Q]
    exact h1
  infer_instance

/-- Case II, the choice of `Γ`. Let `K ≠ 1` be a finite nilpotent group, `primes` a finite set of `t`
numbers that contains every prime dividing `|K|`, `d` the data of a rich `L(K; A)`, and suppose the
`v_e`, `e` in `E`, span `V(K)`. Write `U_p`, `V_p` for the `p`-parts. A map `φ_p : V_p → F_p` is given as
a homomorphism on all of `V(K)`; it is trivial on the other parts, and `F_p` is written multiplicatively,
so `φ_p(v) = 0` reads `φ p v = 1`. An element of `X_p` is an element of `X` of `p`-power order. There are
`Γ₀ ⊆ E`, `e` in `E`, finite sets of primes `D₀`, `B`, `D`, elements `g_p` of `E` and `x_p` of `X`, maps
`φ_p` and a set `Γ` of pairs such that

* `Γ₀` is maximal with `U(Γ₀ × 1) ≠ V(K)`, and `e` is not in `Γ₀`;
* `D₀` is the set of primes `p` with `U_p(Γ₀ × 1) ≠ V_p`, and it is non-empty;
* for `p` in `D₀`: `U_p(Γ₀ × 1)` is the kernel of `φ_p` on `V_p`, and `φ_p(v_e) ≠ 0`;
* if `p` in `D₀` is good, that is, `U_p(Γ₀ × 1)` is invariant under `X_p`, then `φ_p(x·v) = φ_p(v)` for
  all `x` in `X` and `v` in `V_p`;
* `B ⊆ D₀`, and for `p` in `B`: `p` is not good, `g_p` is in `Γ₀`, `x_p` is in `X_p`, and
  `φ_p(x_p·v_{g_p}) ≠ 0`;
* `Γ` is `Γ₀ × 1` together with the pairs `(g_p, x_p)`, `p` in `B`, and `U_p(Γ) = U_p(Γ₀ × 1)` for every
  prime `p` outside `B`;
* `D = D₀ \ B` is the set of primes `p` with `U_p(Γ) ≠ V_p`, it is non-empty, and `|D| + |B| ≤ t`;
* `K / H(Γ)` is cyclic, and the primes dividing its order are those in `D`;
* `|D| = 1`, or all `p` in `D` are good;
* at most `1 + |B|` copies `x` occur in `Γ`. -/
theorem lem_choice {primes : Finset ℕ} {K : Type u} [Group K] [Finite K] [Nontrivial K]
    [Group.IsNilpotent K] (hK : (Nat.card K).primeFactors ⊆ primes)
    {m : ℕ} [NeZero m] {A : ZMod m → Set K} (d : RichData primes A)
    (hspan : Subgroup.closure (Set.range fun e : d.VecIndex => d.vec e.1 e.2) = ⊤) :
    ∃ (Γ₀ : Set d.VecIndex) (e : d.VecIndex) (D₀ B D : Finset ℕ) (g : ℕ → d.VecIndex) (x : ℕ → d.X)
      (φ : ∀ p : ℕ, FrattiniQuot K →* Multiplicative (ZMod p)) (Γ : Set (d.VecIndex × d.X)),
      Maximal (fun S : Set d.VecIndex => d.gammaSpan (S ×ˢ {1}) ≠ ⊤) Γ₀ ∧
      e ∉ Γ₀ ∧
      (∀ p, p ∈ D₀ ↔ p.Prime ∧ ∃ P : Sylow p K, d.gammaSpanPart (Γ₀ ×ˢ {1}) P ≠
        (P : Subgroup K).map (QuotientGroup.mk' (frattini K))) ∧
      D₀.Nonempty ∧
      (∀ p ∈ D₀, ∀ P : Sylow p K,
        (∀ v ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K)),
          (φ p v = 1 ↔ v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P)) ∧
        φ p (d.vec e.1 e.2) ≠ 1 ∧
        ((∀ y : d.X, (∃ k, orderOf y = p ^ k) → ∀ v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P,
            d.act y v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P) →
          ∀ y : d.X, ∀ v ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K)),
            φ p (d.act y v) = φ p v)) ∧
      B ⊆ D₀ ∧
      (∀ p ∈ B,
        (∀ P : Sylow p K, ¬ ∀ y : d.X, (∃ k, orderOf y = p ^ k) →
          ∀ v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P, d.act y v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P) ∧
        g p ∈ Γ₀ ∧ (∃ k, orderOf (x p) = p ^ k) ∧
        φ p (d.act (x p) (d.vec (g p).1 (g p).2)) ≠ 1) ∧
      Γ = Γ₀ ×ˢ {1} ∪ {q | ∃ p ∈ B, q = (g p, x p)} ∧
      (∀ p : ℕ, p.Prime → p ∉ B → ∀ P : Sylow p K,
        d.gammaSpanPart Γ P = d.gammaSpanPart (Γ₀ ×ˢ {1}) P) ∧
      D = D₀ \ B ∧
      (∀ p, p ∈ D ↔ p.Prime ∧ ∃ P : Sylow p K, d.gammaSpanPart Γ P ≠
        (P : Subgroup K).map (QuotientGroup.mk' (frattini K))) ∧
      D.Nonempty ∧
      D.card + B.card ≤ primes.card ∧
      IsCyclic (K ⧸ d.gammaSubgroup Γ) ∧
      (Nat.card (K ⧸ d.gammaSubgroup Γ)).primeFactors = D ∧
      (D.card = 1 ∨ ∀ p ∈ D, ∀ P : Sylow p K, ∀ y : d.X, (∃ k, orderOf y = p ^ k) →
        ∀ v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P, d.act y v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P) ∧
      {y : d.X | ∃ f, (f, y) ∈ Γ}.ncard ≤ 1 + B.card := by
  classical
  obtain ⟨Γ₀, e, hmax, he, htop⟩ := d.exists_maximal hspan
  let D₀ : Finset ℕ := (Nat.card K).primeFactors.filter fun p => ∃ P : Sylow p K,
    d.gammaSpanPart (Γ₀ ×ˢ {1}) P ≠ (P : Subgroup K).map (QuotientGroup.mk' (frattini K))
  have hD₀ : ∀ p, p ∈ D₀ ↔ p.Prime ∧ ∃ P : Sylow p K, d.gammaSpanPart (Γ₀ ×ˢ {1}) P ≠
      (P : Subgroup K).map (QuotientGroup.mk' (frattini K)) := by
    intro p
    refine ⟨fun h => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1,
      (Finset.mem_filter.mp h).2⟩, fun ⟨hp, P, hP⟩ => Finset.mem_filter.mpr ⟨?_, P, hP⟩⟩
    have : Fact p.Prime := ⟨hp⟩
    refine Nat.mem_primeFactors.mpr ⟨hp, ?_, Nat.card_pos.ne'⟩
    rcases P.2.card_eq_or_dvd with h | h
    · have h1 : (P : Subgroup K) = ⊥ := Subgroup.card_eq_one.mp h
      refine absurd (le_antisymm inf_le_right ?_) hP
      rw [h1, Subgroup.map_bot]
      exact bot_le
    · exact h.trans (Subgroup.card_subgroup_dvd_card _)
  have hne : D₀.Nonempty := by
    by_contra hcon
    apply hmax.prop
    let P : ∀ p : (Nat.card K).primeFactors, Sylow p K := fun p => default
    have h1 : d.gammaSpan Set.univ = ⊤ := by
      rw [eq_top_iff, ← d.generate, Subgroup.closure_le]
      rintro v ⟨j, x, i, rfl⟩
      exact d.act_vec_mem (e := ⟨j, i⟩) (Set.mem_univ _)
    rw [eq_top_iff, ← h1, d.gammaSpan_eq_iSup Set.univ P]
    refine iSup_le fun p => ?_
    have h2 : d.gammaSpanPart (Γ₀ ×ˢ {1}) (P p) =
        (P p : Subgroup K).map (QuotientGroup.mk' (frattini K)) := by
      by_contra h3
      exact hcon ⟨p, (hD₀ p).mpr ⟨Nat.prime_of_mem_primeFactors p.2, P p, h3⟩⟩
    exact inf_le_right.trans (h2.ge.trans inf_le_left)
  have hφ : ∀ p, ∃ φ : FrattiniQuot K →* Multiplicative (ZMod p), p ∈ D₀ → ∃ N : ℕ,
      (∀ P : Sylow p K,
        (∀ w : FrattiniQuot K, w ^ N ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K))) ∧
        ∀ v ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K)), v ^ N = v) ∧
      (∀ w, φ w = 1 ↔ w ^ N ∈ d.gammaSpan (Γ₀ ×ˢ {1})) ∧ φ (d.vec e.1 e.2) ≠ 1 := by
    intro p
    by_cases hp : p ∈ D₀
    · obtain ⟨hpp, P, hP⟩ := (hD₀ p).mp hp
      have : Fact p.Prime := ⟨hpp⟩
      obtain ⟨N, hN⟩ := exists_primePart (K := K) p
      obtain ⟨φ, h1, h2⟩ := d.exists_phi P (hN P) htop hP
      exact ⟨φ, fun _ => ⟨N, hN, h1, h2⟩⟩
    · exact ⟨1, fun h => absurd h hp⟩
  choose φ hφ using hφ
  have hker : ∀ p ∈ D₀, ∀ P : Sylow p K,
      ∀ v ∈ (P : Subgroup K).map (QuotientGroup.mk' (frattini K)),
        (φ p v = 1 ↔ v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P) := by
    intro p hp P v hv
    obtain ⟨N, hN, h1, -⟩ := hφ p hp
    rw [h1, (hN P).2 v hv]
    exact ⟨fun h => ⟨h, hv⟩, fun h => h.1⟩
  obtain ⟨B, hBD, hBbad, hDne, hDgood⟩ := exists_split D₀ hne fun p => ∀ P : Sylow p K,
    ∀ y : d.X, (∃ k, orderOf y = p ^ k) → ∀ v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P,
      d.act y v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P
  have hBbad' : ∀ p ∈ B, ∀ P : Sylow p K, ¬ ∀ y : d.X, (∃ k, orderOf y = p ^ k) →
      ∀ v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P, d.act y v ∈ d.gammaSpanPart (Γ₀ ×ˢ {1}) P := by
    intro p hp P h
    have : Fact p.Prime := ⟨((hD₀ p).mp (hBD hp)).1⟩
    exact hBbad p hp fun P' => RichData.sylow_eq P P' ▸ h
  have hgx : ∀ p, ∃ (g : d.VecIndex) (x : d.X), p ∈ B → g ∈ Γ₀ ∧ (∃ k, orderOf x = p ^ k) ∧
      φ p (d.act x (d.vec g.1 g.2)) ≠ 1 := by
    intro p
    by_cases hp : p ∈ B
    · have : Fact p.Prime := ⟨((hD₀ p).mp (hBD hp)).1⟩
      let P : Sylow p K := default
      obtain ⟨g, x, h⟩ := d.exists_bad P (hker p (hBD hp) P) (hBbad' p hp P)
      exact ⟨g, x, fun _ => h⟩
    · exact ⟨e, 1, fun h => absurd h hp⟩
  choose g x hgx using hgx
  let Γ : Set (d.VecIndex × d.X) := Γ₀ ×ˢ {1} ∪ {q | ∃ p ∈ B, q = (g p, x p)}
  have hother : ∀ p : ℕ, p.Prime → p ∉ B → ∀ P : Sylow p K,
      d.gammaSpanPart Γ P = d.gammaSpanPart (Γ₀ ×ˢ {1}) P := by
    intro p hp hpB P
    have : Fact p.Prime := ⟨hp⟩
    exact d.part_eq_of_not_mem P
      (fun q hq => ⟨((hD₀ q).mp (hBD hq)).1, (hgx q hq).1, (hgx q hq).2.1⟩) hpB
  have hfull : ∀ p ∈ B, ∀ P : Sylow p K, d.gammaSpanPart Γ P =
      (P : Subgroup K).map (QuotientGroup.mk' (frattini K)) := by
    intro p hp P
    have : Fact p.Prime := ⟨((hD₀ p).mp (hBD hp)).1⟩
    obtain ⟨N, hN, h1, -⟩ := hφ p (hBD hp)
    exact d.part_eq_top P (hN P) Set.subset_union_left h1
      (d.act_vec_mem (Or.inr ⟨p, hp, rfl⟩)) (hgx p hp).2.2
  have hD : ∀ p, p ∈ D₀ \ B ↔ p.Prime ∧ ∃ P : Sylow p K, d.gammaSpanPart Γ P ≠
      (P : Subgroup K).map (QuotientGroup.mk' (frattini K)) := by
    intro p
    rw [Finset.mem_sdiff, hD₀]
    constructor
    · rintro ⟨⟨hp, P, hP⟩, hpB⟩
      exact ⟨hp, P, by rwa [hother p hp hpB P]⟩
    · rintro ⟨hp, P, hP⟩
      have hpB : p ∉ B := fun h => hP (hfull p h P)
      exact ⟨⟨hp, P, by rwa [← hother p hp hpB P]⟩, hpB⟩
  refine ⟨Γ₀, e, D₀, B, D₀ \ B, g, x, φ, Γ, hmax, he, hD₀, hne, ?_, hBD, ?_, rfl, hother, rfl, hD,
    hDne, ?_, ?_, ?_, hDgood, ?_⟩
  · intro p hp P
    have : Fact p.Prime := ⟨((hD₀ p).mp hp).1⟩
    obtain ⟨N, -, -, h2⟩ := hφ p hp
    exact ⟨hker p hp P, h2, fun h => d.phi_act P (hker p hp P) h⟩
  · exact fun p hp => ⟨hBbad' p hp, hgx p hp⟩
  · rw [Finset.card_sdiff_add_card_eq_card hBD]
    exact Finset.card_le_card ((Finset.filter_subset _ _).trans hK)
  · refine isCyclic_quotient d Γ fun p hp P => ?_
    have : Fact p.Prime := ⟨hp⟩
    by_cases hpD : p ∈ D₀ \ B
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hpD
      rw [hother p hp h2 P]
      exact d.relIndex_part P (hker p h1 P)
    · left
      have h : d.gammaSpanPart Γ P = (P : Subgroup K).map (QuotientGroup.mk' (frattini K)) := by
        by_contra h
        exact hpD ((hD p).mpr ⟨hp, P, h⟩)
      rw [h, Subgroup.relIndex_self]
  · ext p
    rw [mem_primeFactors_quotient, hD]
  · have hsub : {y : d.X | ∃ f, (f, y) ∈ Γ} ⊆ ((insert 1 (B.image x) : Finset d.X) : Set d.X) := by
      rintro y ⟨f, (h | ⟨p, hp, h⟩)⟩
      · exact Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inl h.2))
      · obtain ⟨-, rfl⟩ := Prod.mk.inj h
        exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x hp))
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    have h1 := Finset.card_insert_le (1 : d.X) (B.image x)
    have h2 := Finset.card_image_le (s := B) (f := x)
    omega

end NilpotentDirectedCycles
