import Mathlib.Tactic.Group
import NilpotentDirectedCycles.Defs.Reserved

/-! The copies `(i, x)` of a reserved layer. -/

namespace NilpotentDirectedCycles

/-- Let `K` be a finite group, `m ≥ 1`, `A 0, …, A (m - 1)` non-empty subsets of `K`, `H` a normal
subgroup, and `d` a Hamiltonian cycle of `L(K / H; C mod H)` with vertices `(i_n, H k_n)` and chosen
labels, as in Lemma 1. Let layer `i` be reserved, that is, `C i` is constant mod `H`. Then

* for each `x` in `K / H` there is exactly one `n` with `i_n = i` and `H k_n = x`: the copy `(i, x)`;
* if `n` is the copy `(i, x)`, then `A'_n = k_n * C i * k_{n+1}⁻¹` (all of `C i` is used), and the
  differences of layer `n` of `L(H; A')` are exactly the `k_n * (a * b⁻¹) * k_n⁻¹` with `a`, `b` in
  `C i`.

`A'_n` is a set of elements of `H`; both equalities are between sets of elements of `K`. -/
theorem lem_copies {K : Type*} [Group K] [Finite K] {m : ℕ} [NeZero m] (A C : ZMod m → Set K)
    (hA : ∀ i, (A i).Nonempty) (H : Subgroup K) [H.Normal] (d : LiftData A C H) (i : ZMod m)
    (hi : Reserved C H i) (x : K ⧸ H) :
    (∃! n, d.IsCopy i x n) ∧
      ∀ n, d.IsCopy i x n →
        (fun h : H => (h : K)) '' d.liftLabels n =
            {y | ∃ c ∈ C i, y = d.rep n * c * (d.rep (n + 1))⁻¹} ∧
          (fun h : H => (h : K)) '' layerDifferences d.liftLabels n =
            {y | ∃ a ∈ C i, ∃ b ∈ C i, y = d.rep n * (a * b⁻¹) * (d.rep n)⁻¹} := by
  have hcopy : ∀ n, d.IsCopy i x n →
      (fun h : H => (h : K)) '' d.liftLabels n =
        {y | ∃ c ∈ C i, y = d.rep n * c * (d.rep (n + 1))⁻¹} := by
    rintro n ⟨-, rfl, -⟩
    rw [d.coe_liftLabels n]
    ext y
    constructor
    · rintro ⟨c, hc, -, hy⟩
      exact ⟨c, hc, hy⟩
    · rintro ⟨c, hc, hy⟩
      exact ⟨c, hc, hi c hc _ (d.lab_mem n), hy⟩
  refine ⟨?_, fun n hn => ⟨hcopy n hn, ?_⟩⟩
  · obtain ⟨n, hn⟩ := d.bijective.2 (i, x)
    obtain ⟨e1, e2⟩ := Prod.mk.inj hn
    refine ⟨n, ⟨hi, e1, e2⟩, ?_⟩
    rintro n' ⟨-, e1', e2'⟩
    exact d.bijective.1 (Prod.ext (e1'.trans e1.symm) (e2'.trans e2.symm))
  · have hmem := fun y => Set.ext_iff.mp (hcopy n hn) y
    ext y
    constructor
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      obtain ⟨a, ha, hua⟩ := (hmem u).1 ⟨u, hu, rfl⟩
      obtain ⟨b, hb, hvb⟩ := (hmem v).1 ⟨v, hv, rfl⟩
      refine ⟨a, ha, b, hb, ?_⟩
      dsimp only
      rw [Subgroup.coe_mul, Subgroup.coe_inv, hua, hvb]
      group
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨u, hu, hua⟩ := (hmem _).2 ⟨a, ha, rfl⟩
      obtain ⟨v, hv, hvb⟩ := (hmem _).2 ⟨b, hb, rfl⟩
      dsimp only at hua hvb
      refine ⟨u * v⁻¹, ⟨u, hu, v, hv, rfl⟩, ?_⟩
      dsimp only
      rw [Subgroup.coe_mul, Subgroup.coe_inv, hua, hvb]
      group

end NilpotentDirectedCycles
