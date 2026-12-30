import Definitions.Def_NilpotentDirectedCycles_HamCycle
import Definitions.Def_NilpotentDirectedCycles_Layered
import Definitions.Def_NilpotentDirectedCycles_Lift
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.QuotientGroup.Defs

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

/-- The map `(n, h) ↦ (i_n, h k_n)` is a bijection from `Z_M × H` to `Z_m × K`. -/
theorem LiftData.unfold_bijective {K : Type*} [Group K] {m : ℕ} [NeZero m] {A C : ZMod m → Set K}
    {H : Subgroup K} [H.Normal] (d : LiftData A C H) :
    Function.Bijective fun p : ZMod (m * Nat.card (K ⧸ H)) × H =>
      (d.idx p.1, (p.2 : K) * d.rep p.1) := by
  have hmk : ∀ (h : H) (k : K), (((h : K) * k : K) : K ⧸ H) = (k : K ⧸ H) := fun h k => by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (h : K)).2 h.2, one_mul]
  constructor
  · rintro ⟨n, h⟩ ⟨n', h'⟩ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have hn : n = n' := by
      apply d.bijective.1
      refine Prod.ext e1 ?_
      have := congrArg (fun k : K => (k : K ⧸ H)) e2
      simpa only [hmk] using this
    subst hn
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel e2))
  · rintro ⟨i, k⟩
    obtain ⟨n, hn⟩ := d.bijective.2 (i, (k : K ⧸ H))
    obtain ⟨e1, e2⟩ := Prod.mk.inj hn
    have hmem : k * (d.rep n)⁻¹ ∈ H := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, e2,
        mul_inv_cancel]
    exact ⟨(n, ⟨_, hmem⟩), Prod.ext e1 (inv_mul_cancel_right k (d.rep n))⟩

end NilpotentDirectedCycles

end

section

open NilpotentDirectedCycles

theorem solution {K : Type*} [Group K] [Finite K] {m : ℕ} [NeZero m] (A C : ZMod m → Set K)
    (hA : ∀ i, (A i).Nonempty) (H : Subgroup K) [H.Normal] (d : LiftData A C H) :
    (∀ n, {x : K | ∃ c ∈ C (d.idx n), (c : K ⧸ H) = (d.lab n : K ⧸ H) ∧
        x = d.rep n * c * (d.rep (n + 1))⁻¹} ⊆ (H : Set K)) ∧
      (HasHamCycle (layeredDigraph d.liftLabels) → HasHamCycle (layeredDigraph A)) := by
  constructor
  · intro n x hx
    rw [← d.coe_liftLabels n] at hx
    obtain ⟨h, -, rfl⟩ := hx
    exact h.2
  · refine HasHamCycle.of_bijective _ d.unfold_bijective ?_
    rintro ⟨n, h⟩ ⟨n', h'⟩ hadj
    obtain ⟨hn, x, ⟨c, hc, -, hx⟩, hh⟩ := hadj
    dsimp only at hn hc hx hh
    subst hn hh
    refine ⟨(d.adj n).1, c, d.subset _ hc, ?_⟩
    dsimp only
    rw [Subgroup.coe_mul, hx]
    simp only [mul_assoc, inv_mul_cancel, mul_one]

end
