import Definitions.Def_NilpotentDirectedCycles_FrattiniQuot
import Definitions.Def_NilpotentDirectedCycles_Layered
import Definitions.Def_NilpotentDirectedCycles_Lift
import Definitions.Def_NilpotentDirectedCycles_Reserved
import Theorems.Thm_NilpotentDirectedCycles_lem_copies
import Theorems.Thm_NilpotentDirectedCycles_lem_differences
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.OrderOfElement

section

namespace NilpotentDirectedCycles

/-- For a finite nilpotent group `K` the quotient `V(K) = K / Φ(K)` is commutative. -/
theorem frattiniQuot_mul_comm {K : Type*} [Group K] [Finite K] [Group.IsNilpotent K]
    (a b : FrattiniQuot K) : a * b = b * a := by
  have hfact : ∀ p : (Nat.card K).primeFactors, Fact (p : ℕ).Prime :=
    fun p => ⟨Nat.prime_of_mem_primeFactors p.2⟩
  obtain ⟨e, -⟩ := frattiniQuot_decomp
    (fun p : (Nat.card K).primeFactors => (default : Sylow (p : ℕ) K))
  apply e.injective
  rw [map_mul, map_mul]
  funext p
  exact mul_comm (e a p) (e b p)

end NilpotentDirectedCycles

end

section

open NilpotentDirectedCycles

theorem solution {K : Type*} [Group K] [Finite K] [Group.IsNilpotent K] {m : ℕ} [NeZero m]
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

end
