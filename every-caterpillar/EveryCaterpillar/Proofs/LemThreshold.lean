import FMS1.Defs.RunningTime
import EveryCaterpillar.Defs.Cover
import EveryCaterpillar.Support.FrameCopy

namespace EveryCaterpillar

open SimpleGraph

/-- Enough outside neighbours give full degree. Let `U` be a vertex cover of `T`, framed by `φ` in `G`, on
a host with more vertices than `T`. Let `u ∈ U` have a leaf exit and at least two exits. If a vertex `v`
outside `φ(U)` has at least `|ex(u)| - 2` neighbours outside `φ(U)`, then after one round `v` is
adjacent to all other vertices. -/
theorem lem_threshold {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W) (U : Finset W)
    (hU : T.IsVertexCover (U : Set W)) (hn : Fintype.card W < Fintype.card V) (φ : W → V)
    (G : SimpleGraph V) (hφ : IsFrame T U φ G) (u : W) (hu : u ∈ U) (hleaf : HasLeafExit T U u)
    (h2 : 2 ≤ (exits T U u).card) (v : V) (hv : v ∉ φ '' (U : Set W))
    (hdeg : (exits T U u).card ≤ (outsideNbrs U φ G v).card + 2) :
    IsFullOutside U φ (FMS1.hStep T G) v := by
  classical
  refine ⟨hv, fun y hyv => ?_⟩
  by_cases hvy : G.Adj v y
  · exact le_hStep T G hvy
  have hy : y ∉ φ '' (U : Set W) := by
    rintro ⟨c, hc, rfl⟩
    exact hvy (hφ.outer c hc v hv).symm
  obtain ⟨q, hqU, huq, hq⟩ := hleaf
  have hmem : ∀ d, d ∈ exits T U u ↔ T.Adj u d ∧ d ∉ U := fun d => by simp [exits]
  have hqE : q ∈ exits T U u := (hmem q).2 ⟨huq, hqU⟩
  obtain ⟨p, hpE, hpq⟩ := Finset.exists_mem_ne (by omega : 1 < (exits T U u).card) q
  have hp := (hmem p).1 hpE
  -- the exits other than `q` and `p` go to outside neighbours of `v`
  have hcard : (((exits T U u).erase q).erase p).card ≤ (outsideNbrs U φ G v).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpq, hpE⟩), Finset.card_erase_of_mem hqE]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (α := (((exits T U u).erase q).erase p)) (β := outsideNbrs U φ G v) (by rw [Fintype.card_coe, Fintype.card_coe]; exact hcard)
  have hUout : ∀ c ∈ U, ∀ w, w ∉ φ '' (U : Set W) → φ c ≠ w := fun c hc w hw e => hw ⟨c, hc, e⟩
  have hqu : q ≠ u := huq.ne'
  have hpu : p ≠ u := hp.1.ne'
  let f : W → V := fun w => if w = u then v else if w = q then φ u else if w = p then y else
    if h : w ∈ ((exits T U u).erase q).erase p then (g ⟨w, h⟩).1 else φ w
  have fu : f u = v := by simp [f]
  have fq : f q = φ u := by simp [f, hqu]
  have fp : f p = y := by simp [f, hpu, hpq]
  have fU : ∀ c ∈ U, c ≠ u → f c = φ c := fun c hc hcu => by
    have h1 : c ≠ q := fun e => hqU (e ▸ hc)
    have h2 : c ≠ p := fun e => hp.2 (e ▸ hc)
    have h3 : c ∉ exits T U u := fun e => ((hmem c).1 e).2 hc
    simp [f, hcu, h1, h2, h3]
  have fR : ∀ d (h : d ∈ ((exits T U u).erase q).erase p), f d = (g ⟨d, h⟩).1 := fun d h => by
    have h' := h
    simp only [Finset.mem_erase] at h'
    have h1 : d ≠ u := ((hmem d).1 h'.2.2).1.ne'
    simp only [f, if_neg h1, if_neg h'.2.1, if_neg h'.1, dif_pos h]
  have fR' : ∀ d ∈ ((exits T U u).erase q).erase p,
      f d ∉ φ '' (U : Set W) ∧ G.Adj v (f d) := fun d h => by
    have := (g ⟨d, h⟩).2
    rw [fR d h]
    simpa only [outsideNbrs, Finset.mem_filter, Finset.mem_univ, true_and] using this
  have hA : ∀ d, d ∈ U ∪ exits T U u →
      d = u ∨ d = q ∨ d = p ∨ d ∈ ((exits T U u).erase q).erase p ∨ (d ∈ U ∧ d ≠ u) := by
    intro d hd
    simp only [Finset.mem_union, Finset.mem_erase] at hd ⊢
    tauto
  have hinj : Set.InjOn f (U ∪ exits T U u : Finset W) := by
    -- the ten pairs of different kinds; the rest by symmetry
    have n1 : f u ≠ f q := by rw [fu, fq]; exact (hUout u hu v hv).symm
    have n2 : f u ≠ f p := by rw [fu, fp]; exact hyv.symm
    have n3 : ∀ d ∈ ((exits T U u).erase q).erase p, f u ≠ f d := fun d h => by
      rw [fu]; exact (fR' d h).2.ne
    have n4 : ∀ d, d ∈ U ∧ d ≠ u → f u ≠ f d := fun d h => by
      rw [fu, fU d h.1 h.2]; exact (hUout d h.1 v hv).symm
    have n5 : f q ≠ f p := by rw [fq, fp]; exact hUout u hu y hy
    have n6 : ∀ d ∈ ((exits T U u).erase q).erase p, f q ≠ f d := fun d h => by
      rw [fq]; exact hUout u hu _ (fR' d h).1
    have n7 : ∀ d, d ∈ U ∧ d ≠ u → f q ≠ f d := fun d h => by
      rw [fq, fU d h.1 h.2]; exact fun e => h.2 (hφ.injective e).symm
    have n8 : ∀ d ∈ ((exits T U u).erase q).erase p, f p ≠ f d := fun d h => by
      rw [fp]; exact fun e => hvy (e ▸ (fR' d h).2)
    have n9 : ∀ d, d ∈ U ∧ d ≠ u → f p ≠ f d := fun d h => by
      rw [fp, fU d h.1 h.2]; exact (hUout d h.1 y hy).symm
    have n10 : ∀ c ∈ ((exits T U u).erase q).erase p, ∀ d, d ∈ U ∧ d ≠ u → f c ≠ f d :=
      fun c hc d h => by
        rw [fU d h.1 h.2]; exact (hUout d h.1 _ (fR' c hc).1).symm
    intro c hc d hd h
    rcases hA c hc with hc | hc | hc | hc | hc <;> rcases hA d hd with hd | hd | hd | hd | hd
    · rw [hc, hd]
    · rw [hc, hd] at h; exact absurd h n1
    · rw [hc, hd] at h; exact absurd h n2
    · rw [hc] at h; exact absurd h (n3 d hd)
    · rw [hc] at h; exact absurd h (n4 d hd)
    · rw [hc, hd] at h; exact absurd h.symm n1
    · rw [hc, hd]
    · rw [hc, hd] at h; exact absurd h n5
    · rw [hc] at h; exact absurd h (n6 d hd)
    · rw [hc] at h; exact absurd h (n7 d hd)
    · rw [hc, hd] at h; exact absurd h.symm n2
    · rw [hc, hd] at h; exact absurd h.symm n5
    · rw [hc, hd]
    · rw [hc] at h; exact absurd h (n8 d hd)
    · rw [hc] at h; exact absurd h (n9 d hd)
    · rw [hd] at h; exact absurd h.symm (n3 c hc)
    · rw [hd] at h; exact absurd h.symm (n6 c hc)
    · rw [hd] at h; exact absurd h.symm (n8 c hc)
    · rw [fR c hc, fR d hd] at h
      exact congrArg Subtype.val (g.injective (Subtype.ext h))
    · exact absurd h (n10 c hc d hd)
    · rw [hd] at h; exact absurd h.symm (n4 c hc)
    · rw [hd] at h; exact absurd h.symm (n7 c hc)
    · rw [hd] at h; exact absurd h.symm (n9 c hc)
    · exact absurd h.symm (n10 d hd c hc)
    · rw [fU c hc.1 hc.2, fU d hd.1 hd.2] at h
      exact hφ.injective h
  have key := hStep_adj_of_partial (φ := φ) (G := G) (a₀ := u) (b₀ := p) hU hn
    (A := U ∪ exits T U u) Finset.subset_union_left f hinj v
    (fun c hc _ => by
      by_cases hcu : c = u
      · exact ⟨q, Finset.mem_union_right _ hqE, by rw [fq, hcu]⟩
      · exact ⟨c, Finset.mem_union_left _ hc, fU c hc hcu⟩)
    (Finset.mem_union_left _ hu) (Finset.mem_union_right _ hpE) hp.1 ?_ ?_
  · rwa [fu, fp] at key
  · intro c hc d hd hcd e1 _
    by_cases hcu : c = u
    · rw [hcu] at hcd e1 ⊢
      rw [fu]
      rcases hA d hd with h | h | h | h | h
      · exact absurd h hcd.ne'
      · rw [h, fq]; exact (hφ.outer u hu v hv).symm
      · exact absurd ⟨rfl, h⟩ e1
      · exact (fR' d h).2
      · rw [fU d h.1 h.2]; exact (hφ.outer d h.1 v hv).symm
    · rw [fU c hc hcu]
      rcases hA d hd with h | h | h | h | h
      · rw [h, fu]; exact hφ.outer c hc v hv
      · exact absurd (hq c (h ▸ hcd.symm)) hcu
      · rw [h, fp]; exact hφ.outer c hc y hy
      · exact hφ.outer c hc _ (fR' d h).1
      · rw [fU d h.1 h.2]; exact hφ.inner c hc d h.1 hcd
  · intro c hc d hd hcd w hw _
    by_cases hcu : c = u
    · rw [hcu] at hcd
      by_cases hdU : d ∈ U
      · exact absurd (Finset.mem_union_left _ hdU) hd
      · exact absurd (Finset.mem_union_right _ ((hmem d).2 ⟨hcd, hdU⟩)) hd
    · rw [fU c hc hcu]; exact hφ.outer c hc w hw

end EveryCaterpillar
