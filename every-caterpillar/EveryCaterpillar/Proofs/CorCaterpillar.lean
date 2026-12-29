import EveryCaterpillar.Defs.Caterpillar
import EveryCaterpillar.Defs.Conj1
import EveryCaterpillar.Support.Copy
import EveryCaterpillar.Proofs.LemCatIso
import EveryCaterpillar.Proofs.LemCatH
import EveryCaterpillar.Proofs.LemCatF2
import EveryCaterpillar.Proofs.LemCatK1
import EveryCaterpillar.Proofs.LemStar

namespace EveryCaterpillar

open SimpleGraph

/-- `Cat 1 l` is a star. -/
theorem cat_one_iso (l : ℕ → ℕ) :
    Nonempty (Cat 1 l ≃g completeBipartiteGraph (Fin 1) (Fin (l 0))) := by
  let e : (Σ i : Fin 1, Fin (l i)) ≃ Fin (l 0) := Equiv.uniqueSigma (fun i : Fin 1 => Fin (l i))
  refine ⟨⟨Equiv.sumCongr (Equiv.refl _) e, ?_⟩⟩
  rintro (i | x) (j | y)
  · have := i.2; have := j.2
    simp [Cat, catAdj]
  · simp [Cat, catAdj, Subsingleton.elim y.1 i]
  · simp [Cat, catAdj, Subsingleton.elim x.1 j]
  · simp [Cat, catAdj]

theorem cor_caterpillar {W : Type*} [Fintype W] (T : SimpleGraph W) (hT : IsCaterpillar T) :
    Conj1AtTwoT T := by
  obtain ⟨k, hk⟩ := hT
  obtain ⟨l, h0, h1, ⟨e⟩⟩ := lem_cat_iso T k hk
  obtain ⟨v, hv⟩ := hk
  have hcard : Fintype.card W = Fintype.card (CatVert k l) := Fintype.card_congr e.toEquiv
  have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.2 ⟨v ⟨0, hv.one_le⟩⟩
  have hTree : (Cat k l).IsTree := (e.isTree_iff).1 hv.isTree
  intro n hn
  suffices h : ∀ G : SimpleGraph (Fin n), FMS1.runningTime T G ≤ Fintype.card W - 1 by
    have := maxRunningTime_le h
    omega
  intro G
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl : k = 1 := by have := hv.one_le; omega
    obtain ⟨e'⟩ := cat_one_iso l
    have hc : Fintype.card W = 1 + l 0 := by
      rw [hcard, Fintype.card_congr e'.toEquiv]; simp
    rw [runningTime_congr_iso (e.trans e') G]
    have h2 := lem_star (1 + l 0) (by omega) n
    rw [Nat.add_sub_cancel_left] at h2
    rw [hc, Nat.add_sub_cancel_left]
    exact (Finset.le_sup' (fun G => FMS1.runningTime _ G) (Finset.mem_univ G)).trans h2
  · rw [runningTime_congr_iso e G]
    rw [hcard] at hn ⊢
    have : FMS1.runningTime (Cat k l) G + 1 ≤ Fintype.card (CatVert k l) := by
      by_cases hH : CaseH k l
      · exact lem_cat_h k l hk2 h0 h1 hTree hH n hn G
      by_cases hg : ∀ i < k, gap l i ≤ 1
      · exact lem_cat_f2 k l hk2 h0 h1 hTree hH hg n hn G
      · push Not at hg
        exact lem_cat_k1 k l hk2 h0 h1 hTree hH hg n hn G
    omega

end EveryCaterpillar
