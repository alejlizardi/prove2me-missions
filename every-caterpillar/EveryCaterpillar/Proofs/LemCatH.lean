import FMS1.Defs.RunningTime
import EveryCaterpillar.Defs.Cat
import EveryCaterpillar.Support.CatExits
import EveryCaterpillar.Proofs.LemFewExits
import EveryCaterpillar.Proofs.LemCatCover
import EveryCaterpillar.Proofs.LemCatSmall
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace EveryCaterpillar

open SimpleGraph

/-- In case H some cover vertex has a single exit, or two exits one of which is a leaf. -/
theorem caseH_exit (k : ℕ) (l : ℕ → ℕ) (hH : CaseH k l) :
    ∃ u x, u ∈ catCover k l ∧ x ∉ catCover k l ∧ (Cat k l).Adj u x ∧
      ((∀ y, (Cat k l).Adj u y → y ∉ catCover k l → y = x) ∨
        ∃ x', x' ≠ x ∧ x' ∉ catCover k l ∧ (Cat k l).Adj u x' ∧
          (∀ c, (Cat k l).Adj x' c → c = u) ∧
          ∀ y, (Cat k l).Adj u y → y ∉ catCover k l → y = x ∨ y = x') := by
  classical
  rcases hH with ⟨i, hi, h2, he, hs⟩ | ⟨i, hl, hc⟩
  · obtain ⟨j, hj, hl, hg⟩ := gap_pos (l := l) (i := i) (by omega)
    have he' := Nat.even_iff.1 he
    refine ⟨.inl ⟨i, by omega⟩, .inl ⟨j, by omega⟩, (inl_mem_catCover _).2 he, ?_,
      (cat_adj_spine _ _).2 (Or.inr hj.symm), Or.inl ?_⟩
    · rw [inl_mem_catCover, Nat.even_iff]
      simp only
      omega
    · intro y hy hyU
      obtain ⟨m, rfl, hm | hm⟩ := cat_bald_adj (i := ⟨i, by omega⟩) hl hy
      · refine absurd ((inl_mem_catCover _).2 ?_) hyU
        rw [← hm, gap_of_hairy hs]
        exact Even.zero
      · exact congrArg Sum.inl (Fin.ext (by simp only at hm ⊢; omega))
  · obtain ⟨hq, hadj, honly⟩ := cat_leaf_exit i hl
    have hu : (Sum.inl i : CatVert k l) ∈ catCover k l := by
      rw [inl_mem_catCover, gap_of_hairy hl]
      exact Even.zero
    have hqm := mem_exits_iff.2 ⟨hadj, hq⟩
    by_cases hx : ∃ x ∈ exits (Cat k l) (catCover k l) (.inl i), x ≠ .inr ⟨i, ⟨0, hl⟩⟩
    · obtain ⟨x, hxm, hne⟩ := hx
      obtain ⟨hxa, hxU⟩ := mem_exits_iff.1 hxm
      refine ⟨.inl i, x, hu, hxU, hxa, Or.inr ⟨_, hne.symm, hq, hadj, honly, ?_⟩⟩
      intro y hy hyU
      by_contra hno
      rw [not_or] at hno
      have : 2 < (exits (Cat k l) (catCover k l) (.inl i)).card :=
        Finset.two_lt_card.2 ⟨y, mem_exits_iff.2 ⟨hy, hyU⟩, x, hxm, _, hqm, hno.1, hno.2, hne⟩
      omega
    · refine ⟨.inl i, _, hu, hq, hadj, Or.inl fun y hy hyU => ?_⟩
      by_contra hne
      exact hx ⟨y, mem_exits_iff.2 ⟨hy, hyU⟩, hne⟩

/-- The two ends of the spine carry at least two leaves together. -/
theorem card_catVert_ge (k : ℕ) (l : ℕ → ℕ) (hk : 2 ≤ k) (h0 : 1 ≤ l 0) (h1 : 1 ≤ l (k - 1)) :
    k + 2 ≤ Fintype.card (CatVert k l) := by
  have h := Finset.add_le_sum (f := fun i : Fin k => l i) (s := Finset.univ)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
    (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin k)) (by rw [Ne, Fin.ext_iff]; simp only; omega)
  have hc : Fintype.card (CatVert k l) = k + ∑ i : Fin k, l i := by simp [CatVert]
  rw [hc]
  simp only at h
  omega

/-- The bound in case H. Let the first and the last of the `k ≥ 2` spine vertices of the caterpillar
`Cat k l` on `t` vertices have a leaf, and let it be in case H: some run of leafless spine vertices has
even length, or some spine vertex with a leaf has at most two exits. Then its process on any graph with
`n ≥ 2t` vertices has running time at most `t - 1`. (That `Cat k l` is a tree is true for all
these `k`, `l`; it is a hypothesis here because it comes for free from the abstract caterpillar.) -/
theorem lem_cat_h (k : ℕ) (l : ℕ → ℕ) (hk : 2 ≤ k) (h0 : 1 ≤ l 0) (h1 : 1 ≤ l (k - 1))
    (hT : (Cat k l).IsTree) (hH : CaseH k l)
    (n : ℕ) (hn : 2 * Fintype.card (CatVert k l) ≤ n) (G : SimpleGraph (Fin n)) :
    FMS1.runningTime (Cat k l) G + 1 ≤ Fintype.card (CatVert k l) := by
  have ht := card_catVert_ge k l hk h0 h1
  by_cases hs : (k = 2 ∧ Fintype.card (CatVert k l) = 5) ∨
      (k ≤ 4 ∧ Fintype.card (CatVert k l) = k + 2)
  · have := lem_cat_small k l hk h0 h1 hs n (by omega) G
    omega
  · obtain ⟨hU, hr⟩ := lem_cat_cover k l hk h0 h1
    obtain ⟨u, x, hu, hx, hux, hex⟩ := caseH_exit k l hH
    have := lem_few_exits (Cat k l) hT (by omega) (catCover k l) (catRank l) hU (k / 2)
      (fun u hu => (hr u hu).1) u x hu hx hux hex (by rwa [Fintype.card_fin]) G
    omega

end EveryCaterpillar
