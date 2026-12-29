import FMS1.Defs.RunningTime
import EveryCaterpillar.Defs.Cat
import EveryCaterpillar.Support.CatCount
import EveryCaterpillar.Support.Copy
import EveryCaterpillar.Proofs.LemCatCover
import EveryCaterpillar.Proofs.LemCatBlocks
import EveryCaterpillar.Proofs.LemEdgeCount
import EveryCaterpillar.Proofs.LemForestRounds
import EveryCaterpillar.Proofs.LemBaldRounds
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace EveryCaterpillar

open SimpleGraph

/-- The bound when some two consecutive spine vertices are leafless. Let the first and the last of the
`k ≥ 2` spine vertices of the caterpillar `Cat k l` on `t` vertices have a leaf, not in case H, and let
the distance back to the last hairy spine vertex be at least 2 somewhere. Then its process on any graph
with `n ≥ 2t` vertices has running time at most `t - 1`. (That `Cat k l` is a tree is true for all
these `k`, `l`; it is a hypothesis here because it comes for free from the abstract caterpillar.) -/
theorem lem_cat_k1 (k : ℕ) (l : ℕ → ℕ) (hk : 2 ≤ k) (h0 : 1 ≤ l 0) (h1 : 1 ≤ l (k - 1))
    (hT : (Cat k l).IsTree) (hH : ¬ CaseH k l) (hgap : ∃ i < k, 2 ≤ gap l i)
    (n : ℕ) (hn : 2 * Fintype.card (CatVert k l) ≤ n) (G : SimpleGraph (Fin n)) :
    FMS1.runningTime (Cat k l) G + 1 ≤ Fintype.card (CatVert k l) := by
  classical
  obtain ⟨hU, hr⟩ := lem_cat_cover k l hk h0 h1
  -- a cover vertex without a leaf
  have hbald : ∃ b : Fin k, 2 ≤ gap l b ∧ Even (gap l b) := by
    obtain ⟨i, hi, hg⟩ := hgap
    have h := half_gap_le_baldCount (l := l) (⟨i, hi⟩ : Fin k)
    have hpos : 0 < baldCount k l := by
      simp only at h
      omega
    obtain ⟨b, hb⟩ := Finset.card_pos.1 hpos
    exact ⟨b, (Finset.mem_filter.1 hb).2⟩
  obtain ⟨b, hb2, hbe⟩ := hbald
  obtain ⟨hblone, hbex⟩ := bald_exits h1 hH b hb2 hbe
  have hbU := (inl_mem_catCover (l := l) b).2 hbe
  have hble := gap_le l b
  have hblt := b.isLt
  have hbne : ∀ j, 1 ≤ l j → b.val ≠ j := by
    intro j hj e
    have := gap_of_hairy hj
    rw [← e] at this
    omega
  have hbk := hbne _ h1
  have hrounds := fun M hM => lem_bald_rounds (Cat k l) hT (catCover k l) (catRank l) hU
    (1 + baldCount k l) (fun u hu => (hr u hu).2)
    (fun u hu => by
      obtain ⟨i, rfl, he⟩ := exists_of_mem_catCover hu
      rcases hairy_or_two_le h0 he with h | h
      · exact (three_le_exits hH i h).trans' (by omega)
      · exact (bald_exits h1 hH i h he).2.ge)
    (fun u hu => by
      obtain ⟨i, rfl, he⟩ := exists_of_mem_catCover hu
      rcases hairy_or_two_le h0 he with h | h
      · exact Or.inl (cat_hasLeafExit i h)
      · exact Or.inr (bald_exits h1 hH i h he).1)
    ⟨_, hbU, hbex, hblone⟩ M hM (by rwa [Fintype.card_fin]) G
  have hcount := lem_edge_count (Cat k l) hT (catCover k l) hU.cover
  have hsum := sum_exits_ge h1 hH
  have hmem : ∀ i : Fin k, 1 ≤ l i → (Sum.inl i : CatVert k l) ∈ catCover k l := by
    intro i hi
    rw [inl_mem_catCover, gap_of_hairy hi]
    exact Even.zero
  have ha := hmem ⟨0, by omega⟩ h0
  have hz := hmem ⟨k - 1, by omega⟩ h1
  by_cases hE : ∃ u v, ((Cat k l).induce (catCover k l : Set (CatVert k l))).Adj u v
  · obtain ⟨P, hP⟩ := lem_cat_blocks k l
    obtain ⟨hA, hB⟩ := hrounds 4 fun H hle => (lem_forest_rounds _ P hP H hle).2 hE
      ⟨⟨_, hbU⟩, fun v hv => hblone v.1 v.2 hv⟩
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, huv⟩ := hE
    have hpos : 0 < ((Cat k l).induce (catCover k l : Set (CatVert k l))).edgeSet.ncard :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv⟩
    have huv' : (Cat k l).Adj u v := huv
    by_cases hL : ∃ c ∈ catCover k l, HasLeafExit (Cat k l) (catCover k l) c ∧
        IsLoneIn (Cat k l) (catCover k l) c
    · have hA' := hB hL
      have h3 : 3 ≤ hairyCount k l := by
        obtain ⟨i, rfl, hi⟩ := exists_of_mem_catCover hu
        obtain ⟨j, rfl, hj⟩ := exists_of_mem_catCover hv
        have hli := hairy_of_cover_adj h0 h1 hH hi hv huv'
        have hlj := hairy_of_cover_adj h0 h1 hH hj hu huv'.symm
        have hij := (cat_adj_spine _ _).1 huv'
        have hi' := i.isLt
        have hj' := j.isLt
        have hS : ∀ m, 1 ≤ l m → m < k → m ≠ 0 → m ≠ k - 1 → 3 ≤ hairyCount k l := by
          intro m hm hmk hm0 hm1
          have h := card_le_hairyCount (k := k) (l := l) {0, m, k - 1} (by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact ⟨by omega, h0⟩
            · exact ⟨hmk, hm⟩
            · exact ⟨by omega, h1⟩)
          rwa [Finset.card_eq_three.2 ⟨0, m, k - 1, by omega, by omega, by omega, rfl⟩] at h
        by_cases hc : i.val ≠ 0 ∧ i.val ≠ k - 1
        · exact hS i hli hi' hc.1 hc.2
        · exact hS j hlj hj' (by omega) (by omega)
      omega
    · have h4 : 4 ≤ hairyCount k l := by
        have hnb : ∀ i : Fin k, 1 ≤ l i → ∃ j : Fin k, 1 ≤ l j ∧
            (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
          intro i hi
          by_contra hno
          refine hL ⟨_, hmem i hi, cat_hasLeafExit i hi, fun c hc hadj => hno ?_⟩
          obtain ⟨j, rfl, hj⟩ := exists_of_mem_catCover hc
          exact ⟨j, hairy_of_cover_adj h0 h1 hH hj (hmem i hi) hadj.symm,
            (cat_adj_spine _ _).1 hadj⟩
        obtain ⟨p, hp, hp'⟩ := hnb ⟨0, by omega⟩ h0
        obtain ⟨q, hq, hq'⟩ := hnb ⟨k - 1, by omega⟩ h1
        simp only at hp' hq'
        have hpb := hbne _ hp
        have hqb := hbne _ hq
        have hqk := q.isLt
        have h := card_le_hairyCount (k := k) (l := l) {0, p.val, q.val, k - 1} (by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact ⟨by omega, h0⟩
          · exact ⟨p.isLt, hp⟩
          · exact ⟨q.isLt, hq⟩
          · exact ⟨by omega, h1⟩)
        rwa [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.card_eq_three.2 ⟨p.val, q.val, k - 1, by omega, by omega, by omega, rfl⟩] at h
      omega
  · have hbot : (Cat k l).induce (catCover k l : Set (CatVert k l)) = ⊥ := by
      ext u v
      rw [bot_adj, iff_false]
      exact fun h => hE ⟨u, v, h⟩
    have hA := (hrounds 0 fun H _ => by rw [hbot, runningTime_bot]).2
      ⟨_, ha, cat_hasLeafExit _ h0, fun c hc hadj => hE ⟨⟨_, ha⟩, ⟨c, hc⟩, hadj⟩⟩
    have h2 := card_le_hairyCount (k := k) (l := l) {0, k - 1} (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨by omega, h0⟩
      · exact ⟨by omega, h1⟩)
    rw [Finset.card_pair (by omega)] at h2
    omega

end EveryCaterpillar
