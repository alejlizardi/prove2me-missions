import Definitions.Def_NilpotentDirectedCycles_Cayley
import Definitions.Def_NilpotentDirectedCycles_HamCycle
import Definitions.Def_NilpotentDirectedCycles_Layered
import Definitions.Def_NilpotentDirectedCycles_Lift
import Theorems.Thm_NilpotentDirectedCycles_lem_1
import Theorems.Thm_NilpotentDirectedCycles_lem_P
import Theorems.Thm_NilpotentDirectedCycles_lem_singleton
import Theorems.Thm_NilpotentDirectedCycles_prop_6
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Set.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Relation
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.GroupTheory.Rank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.Data.Set.Card
import Mathlib.Order.Minimal
import Mathlib.GroupTheory.SpecificGroups.ZGroup
import Mathlib.Order.Preorder.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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

/-- If `L(K / H; C mod H)` has a directed Hamiltonian cycle, then representatives and labels can be
chosen along it: the data `LiftData A C H` of Lemma 1 exist. -/
theorem exists_liftData {K : Type*} [Group K] [Finite K] {m : ℕ} [NeZero m] {A C : ZMod m → Set K}
    (hC : ∀ i, (C i).Nonempty) (hCA : ∀ i, C i ⊆ A i) (H : Subgroup K) [H.Normal]
    (h : HasHamCycle (layeredDigraph (layersMod C H))) : Nonempty (LiftData A C H) := by
  unfold HasHamCycle at h
  rw [Nat.card_prod, Nat.card_zmod] at h
  obtain ⟨c, hc, hadj⟩ := h
  choose rep hrep using fun n => QuotientGroup.mk_surjective (c n).2
  have hlab : ∀ n, ∃ a ∈ C (c n).1, (c (n + 1)).2 = (c n).2 * (a : K ⧸ H) := by
    intro n
    obtain ⟨-, _, ⟨a, ha, rfl⟩, h⟩ := hadj n
    exact ⟨a, ha, h⟩
  choose lab hlabC hlabs using hlab
  have hpair : (fun n => ((c n).1, (rep n : K ⧸ H))) = c := funext fun n => Prod.ext rfl (hrep n)
  exact ⟨{ nonempty := hC
           subset := hCA
           idx := fun n => (c n).1
           rep := rep
           lab := lab
           bijective := by rw [hpair]; exact hc
           adj := fun n => by rw [hrep, hrep]; exact hadj n
           lab_mem := hlabC
           rep_succ := fun n => by rw [hrep, hrep]; exact hlabs n }⟩

end NilpotentDirectedCycles

end

section

namespace NilpotentDirectedCycles

open scoped Pointwise

/-- The normal closure of the elements `a * b⁻¹`, `a`, `b` in `T`, is proper if `T` lies in one coset
of a proper normal subgroup. -/
theorem normalClosure_ne_top_of_coset {G : Type*} [Group G] (T : Set G)
    (hcoset : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧ ∃ g : G, T ⊆ g • (N : Set G)) :
    Subgroup.normalClosure {d : G | ∃ a ∈ T, ∃ b ∈ T, d = a * b⁻¹} ≠ ⊤ := by
  obtain ⟨N, hN, hne, g, hg⟩ := hcoset
  intro h
  apply hne
  rw [← top_le_iff, ← h]
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨a, ha, b, hb, rfl⟩
  obtain ⟨x, hx, rfl⟩ := hg ha
  obtain ⟨y, hy, rfl⟩ := hg hb
  have h1 := hN.conj_mem _ (N.mul_mem hx (N.inv_mem hy)) g
  simpa [smul_eq_mul, mul_assoc] using h1

/-- `L(G; T)` with one layer is the Cayley digraph `(G; T)`. -/
theorem hasHamCycle_cayley_of_layered {G : Type*} [Group G] [Finite G] (T : Set G)
    (h : HasHamCycle (layeredDigraph fun _ : ZMod 1 => T)) : HasHamCycle (cayleyDigraph T) := by
  refine HasHamCycle.of_bijective Prod.snd ⟨?_, fun g => ⟨(0, g), rfl⟩⟩ ?_ h
  · rintro ⟨i, x⟩ ⟨j, y⟩ hxy
    exact Prod.ext (Subsingleton.elim (α := Fin 1) i j) hxy
  · rintro x y ⟨-, a, ha, hxy⟩
    exact ⟨a, ha, hxy⟩

end NilpotentDirectedCycles

end

section

open NilpotentDirectedCycles
open scoped Pointwise

theorem solution {G : Type*} [Group G] [Finite G] [Nontrivial G] [Group.IsNilpotent G]
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → (Nat.card G).primeFactors.card < p)
    (T : Set G) (hT : Subgroup.closure T = ⊤)
    (hcoset : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧ ∃ g : G, T ⊆ g • (N : Set G)) :
    HasHamCycle (cayleyDigraph T) := by
  have hTne : T.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    rw [Subgroup.closure_empty] at hT
    exact bot_ne_top hT
  obtain ⟨t, ht⟩ := hTne
  obtain ⟨H, hH⟩ : ∃ H, H = Subgroup.normalClosure {d : G | ∃ a ∈ T, ∃ b ∈ T, d = a * b⁻¹} :=
    ⟨_, rfl⟩
  have hne : H ≠ ⊤ := by rw [hH]; exact normalClosure_ne_top_of_coset T hcoset
  have hN : H.Normal := by rw [hH]; infer_instance
  have hconst : ∀ a ∈ T, ∀ b ∈ T, (a : G ⧸ H) = (b : G ⧸ H) := by
    intro a ha b hb
    have h : a * b⁻¹ ∈ H := by
      rw [hH]; exact Subgroup.subset_normalClosure ⟨a, ha, b, hb, rfl⟩
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h
    exact mul_inv_eq_one.mp h
  let A : ZMod 1 → Set G := fun _ => T
  have himg : (fun a : G => (a : G ⧸ H)) '' T = {(t : G ⧸ H)} := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact hconst a ha t ht
    · rintro rfl
      exact ⟨t, ht, rfl⟩
  have hquot : HasHamCycle (layeredDigraph (layersMod A H)) := by
    rw [lem_singleton (layersMod A H) (fun _ => (t : G ⧸ H)) (fun _ => himg)]
    have h1 := MonoidHom.map_closure (QuotientGroup.mk' H) T
    rw [hT, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective H)] at h1
    have h2 : (QuotientGroup.mk' H : G → G ⧸ H) '' T = {(t : G ⧸ H)} := himg
    rw [h2] at h1
    simpa using h1.symm
  obtain ⟨d⟩ := exists_liftData (A := A) (C := A) (fun _ => ⟨t, ht⟩) (fun _ => subset_rfl) H hquot
  obtain ⟨r, c, hc⟩ : ∃ (r : ℕ) (c : Fin (r + 1) → G), T = Set.range c := by
    have hTn : Nonempty T := ⟨⟨t, ht⟩⟩
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin T
    cases n with
    | zero => exact (e ⟨t, ht⟩).elim0
    | succ r =>
      refine ⟨r, fun i => e.symm i, ?_⟩
      rw [← Function.comp_def, e.symm.surjective.range_comp, Subtype.range_coe]
  have hp : ∀ p ∈ (Nat.card G).primeFactors, p.Prime := fun p h => Nat.prime_of_mem_primeFactors h
  obtain ⟨R, -⟩ := lem_P (primes := (Nat.card G).primeFactors) subset_rfl d hne {0}
    (Set.singleton_nonempty _) (fun _ _ => hconst)
    (by rw [hH]; simp [layerDifferences, A]) (fun _ => r) (fun _ => c) (fun _ => hc)
  have hsub : (Nat.card H).primeFactors ⊆ (Nat.card G).primeFactors :=
    Nat.primeFactors_mono (Subgroup.card_subgroup_dvd_card H) Nat.card_pos.ne'
  exact hasHamCycle_cayley_of_layered T ((lem_1 A A (fun _ => ⟨t, ht⟩) H d).2
    (prop_6 hp (fun p h => hprimes p (hp p h) (Nat.dvd_of_mem_primeFactors h)) hsub ⟨R⟩))

end
