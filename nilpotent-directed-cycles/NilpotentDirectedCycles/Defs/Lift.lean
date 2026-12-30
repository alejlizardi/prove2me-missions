import Mathlib.GroupTheory.QuotientGroup.Defs
import NilpotentDirectedCycles.Defs.Layered

/-! The labels `A'_n` that a Hamiltonian cycle of a quotient layered digraph gives on the normal
subgroup. -/

namespace NilpotentDirectedCycles

/-- The layers `C mod H`: layer `i` is the image of `C i` in the quotient group `K ⧸ H`. -/
def layersMod {K : Type*} [Group K] {m : ℕ} (C : ZMod m → Set K) (H : Subgroup K) :
    ZMod m → Set (K ⧸ H) :=
  fun i => (fun a : K => (a : K ⧸ H)) '' C i

/-- The data from which the labels `A'_n` are made. `H` is a normal subgroup of `K`, every `C i` is a
non-empty subset of `A i`, and `M = m * |K / H|`. The data are a Hamiltonian cycle `Γ` of
`L(K / H; C mod H)`, whose `n`-th vertex (`n` modulo `M`) is `(idx n, H * rep n)`, together with the
chosen representatives `rep n` in `K` and a chosen label `lab n` in `C (idx n)` of the `n`-th arc.

The source writes `(i_n, H k_n)` for the vertices and `c_n` for the labels: `i_n = idx n`,
`k_n = rep n`, `c_n = lab n`. As `H` is normal, the coset `H k` is the class of `k` in `K ⧸ H`. -/
structure LiftData {K : Type*} [Group K] {m : ℕ} [NeZero m] (A C : ZMod m → Set K)
    (H : Subgroup K) [H.Normal] where
  /-- every `C i` is non-empty -/
  nonempty : ∀ i, (C i).Nonempty
  /-- every `C i` is a subset of `A i` -/
  subset : ∀ i, C i ⊆ A i
  /-- the layer `i_n` of the `n`-th vertex -/
  idx : ZMod (m * Nat.card (K ⧸ H)) → ZMod m
  /-- the representative `k_n` of the coset of the `n`-th vertex -/
  rep : ZMod (m * Nat.card (K ⧸ H)) → K
  /-- the label `c_n` of the `n`-th arc -/
  lab : ZMod (m * Nat.card (K ⧸ H)) → K
  /-- the cycle contains every vertex exactly once -/
  bijective : Function.Bijective fun n => (idx n, (rep n : K ⧸ H))
  /-- consecutive vertices are joined by an arc of `L(K / H; C mod H)` -/
  adj : ∀ n, (layeredDigraph (layersMod C H)).Adj (idx n, (rep n : K ⧸ H))
    (idx (n + 1), (rep (n + 1) : K ⧸ H))
  /-- the label is taken from the layer of the `n`-th vertex -/
  lab_mem : ∀ n, lab n ∈ C (idx n)
  /-- the label leads from the `n`-th coset to the next one -/
  rep_succ : ∀ n, (rep (n + 1) : K ⧸ H) = (rep n : K ⧸ H) * (lab n : K ⧸ H)

/-- The labels `A'_n = { k_n * c * k_{n+1}⁻¹ : c in C_{i_n}, c = c_n mod H }`, for `n` modulo
`M = m * |K / H|`, as subsets of the group `H`. The index `n + 1` is taken modulo `M`.

By `coe_liftLabels` below no element is lost by passing to `H`. -/
def LiftData.liftLabels {K : Type*} [Group K] {m : ℕ} [NeZero m] {A C : ZMod m → Set K}
    {H : Subgroup K} [H.Normal] (d : LiftData A C H) (n : ZMod (m * Nat.card (K ⧸ H))) : Set H :=
  {h | ∃ c ∈ C (d.idx n), (c : K ⧸ H) = (d.lab n : K ⧸ H) ∧
    (h : K) = d.rep n * c * (d.rep (n + 1))⁻¹}

/-- Seen in `K`, the set `A'_n` is exactly `{ k_n * c * k_{n+1}⁻¹ : c in C_{i_n}, c = c_n mod H }`:
all these elements lie in `H`. -/
theorem LiftData.coe_liftLabels {K : Type*} [Group K] {m : ℕ} [NeZero m] {A C : ZMod m → Set K}
    {H : Subgroup K} [H.Normal] (d : LiftData A C H) (n : ZMod (m * Nat.card (K ⧸ H))) :
    (fun h : H => (h : K)) '' d.liftLabels n =
      {x | ∃ c ∈ C (d.idx n), (c : K ⧸ H) = (d.lab n : K ⧸ H) ∧
        x = d.rep n * c * (d.rep (n + 1))⁻¹} := by
  ext x
  constructor
  · rintro ⟨h, ⟨c, hc, hcn, hx⟩, rfl⟩
    exact ⟨c, hc, hcn, hx⟩
  · rintro ⟨c, hc, hcn, rfl⟩
    refine ⟨⟨_, ?_⟩, ⟨c, hc, hcn, rfl⟩, rfl⟩
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, d.rep_succ n, hcn, mul_inv_cancel]

end NilpotentDirectedCycles
