import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.GroupTheory.Nilpotent
import NilpotentDirectedCycles.Defs.Cayley
import NilpotentDirectedCycles.Defs.HamCycle
import NilpotentDirectedCycles.Proofs.Lem1
import NilpotentDirectedCycles.Proofs.LemSingleton
import NilpotentDirectedCycles.Proofs.LemP
import NilpotentDirectedCycles.Proofs.Prop6
import NilpotentDirectedCycles.Support.LiftOfHam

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

/-- Theorem 5. Let `G ≠ 1` be a finite nilpotent group, `t` the number of primes dividing `|G|`, and
suppose every prime dividing `|G|` is greater than `t`. Let `T` be a generating set of `G` whose
elements all lie in one coset `g N` of a proper normal subgroup `N`. Then the Cayley digraph `(G; T)`
has a directed Hamiltonian cycle. -/
theorem thm_5 {G : Type*} [Group G] [Finite G] [Nontrivial G] [Group.IsNilpotent G]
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

end NilpotentDirectedCycles
