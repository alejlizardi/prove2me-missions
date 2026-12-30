import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Logic.Relation
import NilpotentDirectedCycles.Defs.FrattiniQuot
import Mathlib.Tactic.Group
import NilpotentDirectedCycles.Defs.Reserved
import NilpotentDirectedCycles.Proofs.LemCopies
import NilpotentDirectedCycles.Proofs.LemDifferences
import NilpotentDirectedCycles.Support.FrattiniComm

/-! Lemma 2: the copies of reserved layers generate. -/

namespace NilpotentDirectedCycles

/-- **Lemma 2.** Let `K` be a finite nilpotent group, `m ≥ 1`, `A 0, …, A (m - 1)` non-empty subsets of
`K`, `H` a normal subgroup, and `d` a Hamiltonian cycle of `L(K / H; C mod H)` with chosen labels, as in
Lemma 1. Let `S` be a set of reserved layers such that `H` is the normal closure in `K` of the
differences `a * b⁻¹` (`a`, `b` in `C i`) of the layers `i` in `S`. Then

* the images in `V(H) = H / Φ(H)` of the differences of the layers `n` of `L(H; A')` that are copies
  `(i, x)` of layers `i` in `S` generate `V(H)`;
* `L(H; A')` is strongly connected: every vertex is reached from every vertex by a directed walk,
  possibly of length 0. -/
theorem lem_2 {K : Type*} [Group K] [Finite K] [Group.IsNilpotent K] {m : ℕ} [NeZero m]
    (A C : ZMod m → Set K) (hA : ∀ i, (A i).Nonempty) (H : Subgroup K) [H.Normal]
    (d : LiftData A C H) (S : Set (ZMod m)) (hS : ∀ i ∈ S, Reserved C H i)
    (hH : H = Subgroup.normalClosure {g : K | ∃ i ∈ S, g ∈ layerDifferences C i}) :
    Subgroup.closure
        {v : FrattiniQuot H | ∃ i ∈ S, ∃ x n, d.IsCopy i x n ∧
          ∃ g ∈ layerDifferences d.liftLabels n, v = (g : FrattiniQuot H)} = ⊤ ∧
      ∀ x y, Relation.ReflTransGen (layeredDigraph d.liftLabels).Adj x y := by
  have hgen : Subgroup.closure
      {v : FrattiniQuot H | ∃ i ∈ S, ∃ x n, d.IsCopy i x n ∧
        ∃ g ∈ layerDifferences d.liftLabels n, v = (g : FrattiniQuot H)} = ⊤ := by
    set T : Subgroup (FrattiniQuot H) := Subgroup.closure
      {v : FrattiniQuot H | ∃ i ∈ S, ∃ x n, d.IsCopy i x n ∧
        ∃ g ∈ layerDifferences d.liftLabels n, v = (g : FrattiniQuot H)} with hT
    -- the elements of `H` whose class lies in `T`, as a subgroup of `K`
    let L : Subgroup K := (T.comap (QuotientGroup.mk' (frattini H))).map H.subtype
    have hle : Subgroup.normalClosure {g : K | ∃ i ∈ S, g ∈ layerDifferences C i} ≤ L := by
      refine (Subgroup.closure_le L).2 fun z hz => ?_
      obtain ⟨g, ⟨i, hi, a, ha, b, hb, rfl⟩, hgz⟩ := Group.mem_conjugatesOfSet_iff.1 hz
      obtain ⟨k, rfl⟩ := isConj_iff.1 hgz
      obtain ⟨⟨n, hn, -⟩, hall⟩ := lem_copies A C hA H d i (hS i hi) (k : K ⧸ H)
      obtain ⟨y, hy, hyk⟩ := (Set.ext_iff.1 (hall n hn).2 _).2 ⟨a, ha, b, hb, rfl⟩
      dsimp only at hyk
      -- `k = h * k_n` with `h` in `H`
      have hmem : k * (d.rep n)⁻¹ ∈ H := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hn.2.2,
          mul_inv_cancel]
      let h : H := ⟨k * (d.rep n)⁻¹, hmem⟩
      refine ⟨h * y * h⁻¹, ?_, ?_⟩
      · -- conjugation by `h` is trivial on `V(H)`
        change (h : FrattiniQuot H) * (y : FrattiniQuot H) * (h : FrattiniQuot H)⁻¹ ∈ T
        rw [frattiniQuot_mul_comm (h : FrattiniQuot H), mul_inv_cancel_right]
        exact Subgroup.subset_closure ⟨i, hi, _, n, hn, y, hy, rfl⟩
      · change k * (d.rep n)⁻¹ * (y : K) * (k * (d.rep n)⁻¹)⁻¹ = k * (a * b⁻¹) * k⁻¹
        rw [hyk]
        group
    refine eq_top_iff.2 fun v _ => ?_
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective v
    obtain ⟨w, hw, hwu⟩ := hle (hH.le u.2)
    obtain rfl : w = u := Subtype.ext hwu
    exact hw
  refine ⟨hgen, lem_differences d.liftLabels (fun n => ⟨⟨_, ?_⟩, d.lab n, d.lab_mem n, rfl, rfl⟩) ?_⟩
  · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, d.rep_succ n, mul_inv_cancel]
  · refine top_le_iff.1 (hgen.ge.trans (Subgroup.closure_mono ?_))
    rintro v ⟨i, -, x, n, -, g, hg, hv⟩
    exact ⟨n, g, hg, hv⟩

end NilpotentDirectedCycles
