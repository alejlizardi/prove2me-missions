import FMS1.Defs.RunningTime
import EveryCaterpillar.Defs.Cover
import EveryCaterpillar.Support.FrameCopy

namespace EveryCaterpillar

open SimpleGraph

/-- One outside neighbour is enough. Let `U` be a vertex cover of `T`, framed by `φ` in `G`, on a host with
more vertices than `T`, and let some `u ∈ U` have exactly two exits and no neighbour in `U`. If `v`,
`x`, `y` are different vertices outside `φ(U)` and `v` is adjacent to `x`, then `v` is adjacent to `y`
after one round. -/
theorem lem_outside_spread {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W)
    (U : Finset W) (hU : T.IsVertexCover (U : Set W)) (hn : Fintype.card W < Fintype.card V)
    (φ : W → V) (G : SimpleGraph V) (hφ : IsFrame T U φ G) (u : W) (hu : u ∈ U)
    (h2 : (exits T U u).card = 2) (hlone : IsLoneIn T U u) (v x y : V)
    (hv : v ∉ φ '' (U : Set W)) (hx : x ∉ φ '' (U : Set W)) (hy : y ∉ φ '' (U : Set W))
    (hvy : v ≠ y) (hxy : x ≠ y) (hvx : G.Adj v x) : (FMS1.hStep T G).Adj v y := by
  classical
  obtain ⟨p, q, hpq, hex⟩ := Finset.card_eq_two.1 h2
  have hmem : ∀ d, d ∈ exits T U u ↔ T.Adj u d ∧ d ∉ U := fun d => by simp [exits]
  have hp := (hmem p).1 (by simp [hex])
  have hq := (hmem q).1 (by simp [hex])
  have hUv : ∀ c ∈ U, φ c ≠ v := fun c hc e => hv ⟨c, hc, e⟩
  have hUx : ∀ c ∈ U, φ c ≠ x := fun c hc e => hx ⟨c, hc, e⟩
  have hUy : ∀ c ∈ U, φ c ≠ y := fun c hc e => hy ⟨c, hc, e⟩
  have hpu : p ≠ u := hp.1.ne'
  have hqu : q ≠ u := hq.1.ne'
  let f : W → V := fun w => if w = u then v else if w = p then y else if w = q then x else φ w
  have fu : f u = v := by simp [f]
  have fp : f p = y := by simp [f, hpu]
  have fq : f q = x := by simp [f, hqu, hpq.symm]
  have fU : ∀ c ∈ U, c ≠ u → f c = φ c := fun c hc hcu => by
    have h1 : c ≠ p := fun e => hp.2 (e ▸ hc)
    have h2 : c ≠ q := fun e => hq.2 (e ▸ hc)
    simp [f, hcu, h1, h2]
  have hA : ∀ d, d ∈ insert p (insert q U) → d = u ∨ d = p ∨ d = q ∨ (d ∈ U ∧ d ≠ u) := by
    intro d hd
    simp only [Finset.mem_insert] at hd
    tauto
  have hinj : Set.InjOn f (insert p (insert q U) : Finset W) := by
    intro c hc d hd h
    rcases hA c hc with rfl | rfl | rfl | ⟨hc1, hcu⟩ <;>
      rcases hA d hd with rfl | rfl | rfl | ⟨hd, hdu⟩
    · rfl
    · exact absurd (fu.symm.trans (h.trans fp)) hvy
    · exact absurd (fu.symm.trans (h.trans fq)) hvx.ne
    · exact absurd ((fU d hd hdu).symm.trans (h.symm.trans fu)) (hUv d hd)
    · exact absurd (fu.symm.trans (h.symm.trans fp)) hvy
    · rfl
    · exact absurd (fq.symm.trans (h.symm.trans fp)) hxy
    · exact absurd ((fU d hd hdu).symm.trans (h.symm.trans fp)) (hUy d hd)
    · exact absurd (fu.symm.trans (h.symm.trans fq)) hvx.ne
    · exact absurd (fq.symm.trans (h.trans fp)) hxy
    · rfl
    · exact absurd ((fU d hd hdu).symm.trans (h.symm.trans fq)) (hUx d hd)
    · exact absurd ((fU c hc1 hcu).symm.trans (h.trans fu)) (hUv c hc1)
    · exact absurd ((fU c hc1 hcu).symm.trans (h.trans fp)) (hUy c hc1)
    · exact absurd ((fU c hc1 hcu).symm.trans (h.trans fq)) (hUx c hc1)
    · exact hφ.injective ((fU c hc1 hcu).symm.trans (h.trans (fU d hd hdu)))
  have key := hStep_adj_of_partial (φ := φ) (G := G) (a₀ := u) (b₀ := p) hU hn
    (A := insert p (insert q U)) (fun c hc => by simp [hc]) f hinj (φ u)
    (fun c hc hcu => ⟨c, by simp [hc], fU c hc fun e => hcu (by rw [e])⟩)
    (by simp [hu]) (by simp) hp.1 ?_ ?_
  · rwa [fu, fp] at key
  · intro c hc d hd hcd e1 _
    by_cases hcu : c = u
    · subst hcu
      rcases hA d hd with rfl | rfl | rfl | ⟨hd, -⟩
      · exact absurd rfl hcd.ne
      · exact absurd ⟨rfl, rfl⟩ e1
      · rw [fu, fq]; exact hvx
      · exact absurd hcd (hlone d hd)
    · rw [fU c hc hcu]
      rcases hA d hd with rfl | rfl | rfl | ⟨hd, hdu⟩
      · exact absurd hcd.symm (hlone c hc)
      · rw [fp]; exact hφ.outer c hc y hy
      · rw [fq]; exact hφ.outer c hc x hx
      · rw [fU d hd hdu]; exact hφ.inner c hc d hd hcd
  · intro c hc d hd hcd w hw _
    by_cases hcu : c = u
    · subst hcu
      have : d ∈ exits T U c := (hmem d).2 ⟨hcd, fun h => hd (by simp [h])⟩
      rw [hex] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact absurd (by simp only [Finset.mem_insert]; tauto) hd
    · rw [fU c hc hcu]; exact hφ.outer c hc w hw

end EveryCaterpillar
