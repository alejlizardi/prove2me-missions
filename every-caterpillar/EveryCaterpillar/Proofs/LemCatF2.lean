import FMS1.Defs.RunningTime
import EveryCaterpillar.Defs.Cat
import EveryCaterpillar.Support.CatCount
import EveryCaterpillar.Proofs.LemCatCover
import EveryCaterpillar.Proofs.LemCatBlocks
import EveryCaterpillar.Proofs.LemEdgeCount
import EveryCaterpillar.Proofs.LemForestRounds
import EveryCaterpillar.Proofs.LemLeafyRounds
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace EveryCaterpillar

open SimpleGraph

/-- The bound when no two consecutive spine vertices are leafless. Let the first and the last of the
`k ≥ 2` spine vertices of the caterpillar `Cat k l` on `t` vertices have a leaf, not in case H, and let
the distance back to the last hairy spine vertex be at most 1 everywhere. Then its process on any graph
with `n ≥ 2t` vertices has running time at most `t - 1`. (That `Cat k l` is a tree is true for all
these `k`, `l`; it is a hypothesis here because it comes for free from the abstract caterpillar.) -/
theorem lem_cat_f2 (k : ℕ) (l : ℕ → ℕ) (hk : 2 ≤ k) (h0 : 1 ≤ l 0) (h1 : 1 ≤ l (k - 1))
    (hT : (Cat k l).IsTree) (hH : ¬ CaseH k l) (hgap : ∀ i < k, gap l i ≤ 1)
    (n : ℕ) (hn : 2 * Fintype.card (CatVert k l) ≤ n) (G : SimpleGraph (Fin n)) :
    FMS1.runningTime (Cat k l) G + 1 ≤ Fintype.card (CatVert k l) := by
  classical
  have hcov := (lem_cat_cover k l hk h0 h1).1.cover
  have hhairy : ∀ u ∈ catCover k l, ∃ i : Fin k, u = .inl i ∧ 1 ≤ l i := by
    intro u hu
    obtain ⟨i, rfl, he⟩ := exists_of_mem_catCover hu
    have := hgap i i.isLt
    exact ⟨i, rfl, (hairy_or_two_le h0 he).resolve_right (by omega)⟩
  have hmem : ∀ i : Fin k, 1 ≤ l i → (Sum.inl i : CatVert k l) ∈ catCover k l := by
    intro i hi
    rw [inl_mem_catCover, gap_of_hairy hi]
    exact Even.zero
  have ha := hmem ⟨0, by omega⟩ h0
  have hb := hmem ⟨k - 1, by omega⟩ h1
  have hs : 2 ≤ (catCover k l).card := by
    refine Finset.one_lt_card.2 ⟨_, ha, _, hb, fun h => ?_⟩
    have := congrArg Fin.val (Sum.inl.inj h)
    simp only at this
    omega
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (catCover k l)
    (fun u => (exits (Cat k l) (catCover k l) u).card) ⟨_, ha⟩
  have h3 : 3 ≤ (exits (Cat k l) (catCover k l) m).card := by
    obtain ⟨i, rfl, hi⟩ := hhairy m hm
    exact three_le_exits hH i hi
  obtain ⟨P, hP⟩ := lem_cat_blocks k l
  have hc : Fintype.card (catCover k l : Set (CatVert k l)) = (catCover k l).card := by simp
  have hround := lem_leafy_rounds (Cat k l) hT (catCover k l) hcov
    (fun u hu => by
      obtain ⟨i, rfl, hi⟩ := hhairy u hu
      exact cat_hasLeafExit i hi)
    _ h3 hmin ⟨m, hm, rfl⟩
    (((Cat k l).induce (catCover k l : Set (CatVert k l))).edgeSet.ncard +
      3 * (catCover k l).card - 6)
    (fun H hle => by
      have := (lem_forest_rounds _ P hP H hle).1 (by omega)
      omega)
    (by
      have : 0 < Fintype.card (CatVert k l) := Fintype.card_pos_iff.2 ⟨.inl ⟨0, by omega⟩⟩
      rw [Fintype.card_fin]
      omega) G
  have hcount := lem_edge_count (Cat k l) hT (catCover k l) hcov
  have hsum := Finset.card_nsmul_le_sum (catCover k l)
    (fun u => (exits (Cat k l) (catCover k l) u).card) _ hmin
  rw [smul_eq_mul] at hsum
  obtain ⟨s, hs'⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h3
  have hmul : (catCover k l).card * (exits (Cat k l) (catCover k l) m).card =
      s * d + 3 * s + 2 * d + 6 := by
    rw [hs', hd]
    ring
  have := Nat.zero_le (s * d)
  generalize s * d = p at *
  omega

end EveryCaterpillar
