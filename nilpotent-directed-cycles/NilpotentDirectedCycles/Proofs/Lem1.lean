import NilpotentDirectedCycles.Defs.HamCycle
import NilpotentDirectedCycles.Defs.Lift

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

/-- Lemma 1 (passing). Let `K` be a finite group, `m ≥ 1`, `A 0, …, A (m - 1)` non-empty subsets of `K`,
`H` a normal subgroup of `K`, and `C i` a non-empty subset of `A i` for every `i`. Let `d` be a
Hamiltonian cycle `Γ` of `L(K / H; C mod H)` with vertices `(i_n, H k_n)` in order, `n` modulo
`M = m * |K / H|`, together with a label `c_n` in `C (i_n)` of the `n`-th arc for every `n`. Put
`A'_n = { k_n * c * k_{n+1}⁻¹ : c in C (i_n), c = c_n mod H }`. Then

* every `A'_n`, as a set of elements of `K`, is contained in `H`;
* if `L(H; A')`, the layered digraph with `M` layers on the group `H`, has a Hamiltonian cycle, then
  so has `L(K; A)`. -/
theorem lem_1 {K : Type*} [Group K] [Finite K] {m : ℕ} [NeZero m] (A C : ZMod m → Set K)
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

end NilpotentDirectedCycles
