import FMS1.Defs.RunningTime
import EveryCaterpillar.Defs.Cover
import EveryCaterpillar.Support.FrameCopy

namespace EveryCaterpillar

open SimpleGraph

/-- The first case of `lem_pair`: `a` has a leaf exit. -/
theorem pair_of_leafExit {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W) (U : Finset W)
    (hU : T.IsVertexCover (U : Set W)) (hn : Fintype.card W < Fintype.card V) (φ : W → V)
    (G : SimpleGraph V) (hφ : IsFrame T U φ G) (z : V) (hz : IsFullOutside U φ G z)
    (a b : W) (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) (h : HasLeafExit T U a) :
    (FMS1.hStep T G).Adj (φ a) (φ b) := by
  classical
  obtain ⟨q, hqU, haq, hq⟩ := h
  have hUz : ∀ c ∈ U, φ c ≠ z := fun c hc e => hz.1 ⟨c, hc, e⟩
  have hqb : q ≠ b := fun e => hqU (e ▸ hb)
  let f : W → V := fun w => if w = b then z else if w = q then φ b else φ w
  have fb : f b = z := by simp [f]
  have fq : f q = φ b := by simp [f, hqb]
  have fU : ∀ c ∈ U, c ≠ b → f c = φ c := fun c hc hcb => by
    have h1 : c ≠ q := fun e => hqU (e ▸ hc)
    simp [f, hcb, h1]
  have hA : ∀ d, d ∈ insert q U → d = b ∨ d = q ∨ (d ∈ U ∧ d ≠ b) := by
    intro d hd
    simp only [Finset.mem_insert] at hd
    tauto
  have hinj : Set.InjOn f (insert q U : Finset W) := by
    intro c hc d hd h
    rcases hA c hc with rfl | rfl | ⟨hc1, hcb⟩ <;> rcases hA d hd with rfl | rfl | ⟨hd1, hdb⟩
    · rfl
    · exact absurd (fq.symm.trans (h.symm.trans fb)) (hUz _ hb)
    · exact absurd ((fU d hd1 hdb).symm.trans (h.symm.trans fb)) (hUz d hd1)
    · exact absurd (fq.symm.trans (h.trans fb)) (hUz _ hb)
    · rfl
    · exact absurd (hφ.injective ((fU d hd1 hdb).symm.trans (h.symm.trans fq))) hdb
    · exact absurd ((fU c hc1 hcb).symm.trans (h.trans fb)) (hUz c hc1)
    · exact absurd (hφ.injective ((fU c hc1 hcb).symm.trans (h.trans fq))) hcb
    · exact hφ.injective ((fU c hc1 hcb).symm.trans (h.trans (fU d hd1 hdb)))
  have key := hStep_adj_of_partial (φ := φ) (G := G) (a₀ := a) (b₀ := q) hU hn
    (A := insert q U) (Finset.subset_insert q U) f hinj z
    (fun c hc _ => by
      by_cases hcb : c = b
      · exact ⟨q, by simp, by rw [fq, hcb]⟩
      · exact ⟨c, by simp [hc], fU c hc hcb⟩)
    (by simp [ha]) (by simp) haq ?_ ?_
  · rwa [fU a ha hab, fq] at key
  · intro c hc d hd hcd e1 _
    by_cases hcb : c = b
    · rw [hcb, fb]
      refine hz.2 _ fun e => hcd.ne (hcb.trans (hinj (by simp [hb]) hd (fb.trans e.symm)))
    · rw [fU c hc hcb]
      rcases hA d hd with rfl | rfl | ⟨hd1, hdb⟩
      · rw [fb]; exact hφ.outer c hc z hz.1
      · exact absurd ⟨hq c hcd.symm, rfl⟩ e1
      · rw [fU d hd1 hdb]; exact hφ.inner c hc d hd1 hcd
  · intro c hc d _ _ w hw hwA
    by_cases hcb : c = b
    · rw [hcb, fb]
      exact hz.2 w fun e => hwA b (by simp [hb]) (fb.trans e.symm)
    · rw [fU c hc hcb]; exact hφ.outer c hc w hw

/-- The second case of `lem_pair`: `a` and a third vertex `c` have no neighbour in `U`, and `c` has a
leaf exit. -/
theorem pair_of_lone {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W) (U : Finset W)
    (hU : T.IsVertexCover (U : Set W)) (hn : Fintype.card W < Fintype.card V) (φ : W → V)
    (G : SimpleGraph V) (hφ : IsFrame T U φ G) (z : V) (hz : IsFullOutside U φ G z)
    (a b c : W) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hla : IsLoneIn T U a) (h : HasLeafExit T U c) (hlc : IsLoneIn T U c) :
    (FMS1.hStep T G).Adj (φ a) (φ b) := by
  classical
  obtain ⟨q, hqU, hcq, hq⟩ := h
  have hUz : ∀ d ∈ U, φ d ≠ z := fun d hd e => hz.1 ⟨d, hd, e⟩
  have hqb : q ≠ b := fun e => hqU (e ▸ hb)
  -- first move `U ∪ {q}` inside itself, then send `b` to `z`
  let s : W → W := fun w => if w = q then b else if w = c then a else if w = a then c else w
  have sq : s q = b := by simp [s]
  have sc : s c = a := by simp [s, hcq.ne]
  have sa : s a = c := by
    have : a ≠ q := fun e => hqU (e ▸ ha)
    simp [s, this, hca.symm]
  have sU : ∀ d ∈ U, d ≠ c → d ≠ a → s d = d := fun d hd h1 h2 => by
    have : d ≠ q := fun e => hqU (e ▸ hd)
    simp [s, this, h1, h2]
  let f : W → V := fun w => if w = b then z else φ (s w)
  have fb : f b = z := by simp [f]
  have fs : ∀ d, d ≠ b → f d = φ (s d) := fun d hd => by simp [f, hd]
  have hA : ∀ d, d ∈ insert q U → d = q ∨ d = c ∨ d = a ∨ (d ∈ U ∧ d ≠ c ∧ d ≠ a) := by
    intro d hd
    simp only [Finset.mem_insert] at hd
    tauto
  have hsU : ∀ d ∈ insert q U, s d ∈ U := by
    intro d hd
    rcases hA d hd with e | e | e | ⟨h1, h2, h3⟩
    · rw [e, sq]; exact hb
    · rw [e, sc]; exact ha
    · rw [e, sa]; exact hc
    · rw [sU d h1 h2 h3]; exact h1
  have hsinj : ∀ d ∈ insert q U, ∀ e ∈ insert q U, d ≠ b → e ≠ b → s d = s e → d = e := by
    intro d hd e he hdb heb h
    rcases hA d hd with h1 | h1 | h1 | ⟨h1, h2, h3⟩ <;>
      rcases hA e he with k1 | k1 | k1 | ⟨k1, k2, k3⟩ <;>
      simp_all
  have hinj : Set.InjOn f (insert q U : Finset W) := by
    intro d hd e he h
    by_cases h1 : d = b <;> by_cases h2 : e = b
    · rw [h1, h2]
    · rw [h1, fb, fs e h2] at h
      exact absurd h.symm (hUz _ (hsU e he))
    · rw [h2, fb, fs d h1] at h
      exact absurd h (hUz _ (hsU d hd))
    · rw [fs d h1, fs e h2] at h
      exact hsinj d hd e he h1 h2 (hφ.injective h)
  have key := hStep_adj_of_partial (φ := φ) (G := G) (a₀ := c) (b₀ := q) hU hn
    (A := insert q U) (Finset.subset_insert q U) f hinj z
    (fun d hd _ => by
      by_cases h1 : d = b
      · exact ⟨q, by simp, by rw [fs q hqb, sq, h1]⟩
      by_cases h2 : d = a
      · exact ⟨c, by simp [hc], by rw [fs c hcb, sc, h2]⟩
      by_cases h3 : d = c
      · exact ⟨a, by simp [ha], by rw [fs a hab, sa, h3]⟩
      · exact ⟨d, by simp [hd], by rw [fs d h1, sU d hd h3 h2]⟩)
    (by simp [hc]) (by simp) hcq ?_ ?_
  · rwa [fs c hcb, sc, fs q hqb, sq] at key
  · intro d hd e he hde e1 _
    by_cases hdb : d = b
    · rw [hdb, fb]
      refine hz.2 _ fun h => hde.ne (hdb.trans (hinj (by simp [hb]) he (fb.trans h.symm)))
    by_cases heb : e = b
    · rw [heb, fb, fs d hdb]
      exact hφ.outer _ (hsU d (by simp [hd])) z hz.1
    have heq : e ≠ q := fun h => e1 ⟨hq d (h ▸ hde.symm), h⟩
    have heU : e ∈ U := (Finset.mem_insert.1 he).resolve_left heq
    have hdc : d ≠ c := fun h => hlc e heU (h ▸ hde)
    have hda : d ≠ a := fun h => hla e heU (h ▸ hde)
    have hec : e ≠ c := fun h => hlc d hd (h ▸ hde.symm)
    have hea : e ≠ a := fun h => hla d hd (h ▸ hde.symm)
    rw [fs d hdb, fs e heb, sU d hd hdc hda, sU e heU hec hea]
    exact hφ.inner d hd e heU hde
  · intro d hd e _ _ w hw hwA
    by_cases hdb : d = b
    · rw [hdb, fb]
      exact hz.2 w fun h => hwA b (by simp [hb]) (fb.trans h.symm)
    · rw [fs d hdb]; exact hφ.outer _ (hsU d (by simp [hd])) w hw

/-- A pair inside the cover, once an outside vertex has full degree. Let `U` be a vertex cover of `T`,
framed by `φ` in `G`, on a host with more vertices than `T`, and let `z` be an outside vertex adjacent
to all other vertices. Let `a ≠ b` be in `U`, and suppose

* `a` has a leaf exit, or
* `a` has no neighbour in `U`, and some `c` in `U` has a leaf exit and no neighbour in `U`.

Then `φ a` and `φ b` are adjacent after one round. -/
theorem lem_pair {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W) (U : Finset W)
    (hU : T.IsVertexCover (U : Set W)) (hn : Fintype.card W < Fintype.card V) (φ : W → V)
    (G : SimpleGraph V) (hφ : IsFrame T U φ G) (z : V) (hz : IsFullOutside U φ G z)
    (a b : W) (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b)
    (h : HasLeafExit T U a ∨
      (IsLoneIn T U a ∧ ∃ c ∈ U, HasLeafExit T U c ∧ IsLoneIn T U c)) :
    (FMS1.hStep T G).Adj (φ a) (φ b) := by
  rcases h with h | ⟨hla, c, hc, h, hlc⟩
  · exact pair_of_leafExit T U hU hn φ G hφ z hz a b ha hb hab h
  · by_cases hca : c = a
    · exact pair_of_leafExit T U hU hn φ G hφ z hz a b ha hb hab (hca ▸ h)
    by_cases hcb : c = b
    · exact (pair_of_leafExit T U hU hn φ G hφ z hz b a hb ha hab.symm (hcb ▸ h)).symm
    · exact pair_of_lone T U hU hn φ G hφ z hz a b c ha hb hc hab hca hcb hla h hlc

end EveryCaterpillar
