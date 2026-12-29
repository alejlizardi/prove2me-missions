import FMS1.Defs.RunningTime
import EveryCaterpillar.Defs.Cover
import EveryCaterpillar.Support.Copy

namespace EveryCaterpillar

open SimpleGraph

/-- One round of the `T[U]`-process, transported by a frame `φ`, is contained in one round of the
`T`-process: a copy of `T[U]` is extended by vertices outside `φ(U)`. -/
theorem hStep_induce_le_comap {V W : Type*} [Fintype V] [Fintype W] {T : SimpleGraph W}
    {U : Finset W} (hU : T.IsVertexCover (U : Set W)) (hn : Fintype.card W ≤ Fintype.card V)
    {φ : W → V} {G : SimpleGraph V} (hφ : IsFrame T U φ G) :
    FMS1.hStep (T.induce (U : Set W)) (G.comap fun u : (U : Set W) => φ u) ≤
      (FMS1.hStep T G).comap fun u : (U : Set W) => φ u := by
  classical
  intro x y hxy
  by_cases hG : (G.comap fun u : (U : Set W) => φ u).Adj x y
  · exact le_hStep T G hG
  obtain ⟨f, hf, hadj, a, b, hab, ha, hb⟩ := (hStep_adj_iff_copy _ _ hxy.ne hG).1 hxy
  obtain ⟨ψ, hinj, hA, hB⟩ := exists_extend U
    (fun w => if h : w ∈ U then φ (f ⟨w, h⟩) else φ w) (Finset.univ \ U.image φ)
    (by
      intro c hc d hd hcd
      have hc' : c ∈ U := hc
      have hd' : d ∈ U := hd
      simp only [hc', hd', dite_true] at hcd
      exact congrArg Subtype.val (hf (Subtype.ext (hφ.injective hcd))))
    (by
      intro c hc
      simp only [hc, dite_true, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      exact Finset.mem_image_of_mem φ (f ⟨c, hc⟩).2)
    (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_image_of_injective _ hφ.injective, Finset.card_univ]
      omega)
  have hA' : ∀ c (hc : c ∈ U), ψ c = φ (f ⟨c, hc⟩) := fun c hc => by rw [hA c hc]; simp [hc]
  have hout : ∀ c ∈ U, ∀ d, d ∉ U → G.Adj (ψ c) (ψ d) := by
    intro c hc d hd
    rw [hA' c hc]
    refine hφ.outer _ (f ⟨c, hc⟩).2 _ ?_
    rintro ⟨u, hu, he⟩
    exact (Finset.mem_sdiff.1 (hB d hd)).2 (he ▸ Finset.mem_image_of_mem φ hu)
  refine IsCopyThrough.hStep_adj (ψ := ψ) ⟨hinj, fun c d hcd => ?_, a, b, hab, ?_, ?_⟩
  · by_cases hc : c ∈ U
    · by_cases hd : d ∈ U
      · rw [hA' c hc, hA' d hd]
        rcases hadj ⟨c, hc⟩ ⟨d, hd⟩ hcd with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨by rw [h1], by rw [h2]⟩)
        · exact Or.inr (Or.inr ⟨by rw [h1], by rw [h2]⟩)
      · exact Or.inl (hout c hc d hd)
    · have hd : d ∈ U := (hU hcd).resolve_left hc
      exact Or.inl (hout d hd c hc).symm
  · rw [hA' a a.2, ← ha]
  · rw [hA' b b.2, ← hb]

/-- A pair that is no edge of `G`, with a copy `ψ` of `T` through it for which `ψ(U) = φ(U)`, lies
inside `φ(U)` and is added by the transported round of the `T[U]`-process. -/
theorem exists_hStep_induce_of_copy {V W : Type*} [Fintype W] {T : SimpleGraph W}
    {U : Finset W} (hU : T.IsVertexCover (U : Set W))
    {φ : W → V} {G : SimpleGraph V} (hφ : IsFrame T U φ G) {x y : V} (hxy : ¬ G.Adj x y)
    {ψ : W → V} (hψ : IsCopyThrough T G x y ψ) (him : ψ '' (U : Set W) = φ '' (U : Set W)) :
    ∃ u v : (U : Set W), φ u = x ∧ φ v = y ∧
      (FMS1.hStep (T.induce (U : Set W)) (G.comap fun u : (U : Set W) => φ u)).Adj u v := by
  obtain ⟨hinj, hadj, a, b, hab, ha, hb⟩ := hψ
  have hmem : ∀ c, ψ c ∈ φ '' (U : Set W) → c ∈ U := by
    intro c hc
    rw [← him] at hc
    obtain ⟨d, hd, he⟩ := hc
    exact hinj he ▸ hd
  have haU : a ∈ U := by
    by_contra h
    have hbU : b ∈ U := (hU hab).resolve_left h
    obtain ⟨v, hv, he⟩ : ψ b ∈ φ '' (U : Set W) := him ▸ Set.mem_image_of_mem ψ hbU
    have := hφ.outer v hv (ψ a) fun h' => h (hmem a h')
    rw [he, ha, hb] at this
    exact hxy this.symm
  have hbU : b ∈ U := by
    by_contra h
    obtain ⟨v, hv, he⟩ : ψ a ∈ φ '' (U : Set W) := him ▸ Set.mem_image_of_mem ψ haU
    have := hφ.outer v hv (ψ b) fun h' => h (hmem b h')
    rw [he, ha, hb] at this
    exact hxy this
  have hex : ∀ c : (U : Set W), ∃ d : (U : Set W), φ d = ψ c := by
    intro c
    obtain ⟨d, hd, he⟩ : ψ c ∈ φ '' (U : Set W) := him ▸ Set.mem_image_of_mem ψ c.2
    exact ⟨⟨d, hd⟩, he⟩
  choose f hf using hex
  refine ⟨f ⟨a, haU⟩, f ⟨b, hbU⟩, (hf _).trans ha, (hf _).trans hb, ?_⟩
  have hback : ∀ c d : (U : Set W), ψ c = ψ d → f c = f d := fun c d h =>
    Subtype.ext (hφ.injective ((hf c).trans (h.trans (hf d).symm)))
  refine IsCopyThrough.hStep_adj (ψ := f) ⟨fun c d hcd => ?_, fun c d hcd => ?_,
    ⟨a, haU⟩, ⟨b, hbU⟩, hab, rfl, rfl⟩
  · exact Subtype.ext (hinj ((hf c).symm.trans ((congrArg (fun u => φ u.1) hcd).trans (hf d))))
  · rcases hadj c d hcd with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      show G.Adj (φ (f c)) (φ (f d))
      rw [hf, hf]
      exact h
    · exact Or.inr (Or.inl ⟨hback _ _ (h1.trans ha.symm), hback _ _ (h2.trans hb.symm)⟩)
    · exact Or.inr (Or.inr ⟨hback _ _ (h1.trans hb.symm), hback _ _ (h2.trans ha.symm)⟩)

/-- Rounds that only use the cover. Let `U` be a vertex cover of `T`, framed by `φ` in `G_{j₀}`, where
`G_i` is the `T`-process from `G`, on a host with at least as many vertices as `T`. Suppose the process
of the induced graph `T[U]`, on its own vertex set `U` and from any start graph that contains `T[U]`,
stops within `M` rounds. Then among the rounds `j₀, ..., j₀ + M` of the `T`-process there is one that
changes nothing, or that adds a pair with a copy `ψ` through it for which `ψ(U)` is not `φ(U)`. -/
theorem lem_cover_rounds {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W) (U : Finset W)
    (hU : T.IsVertexCover (U : Set W)) (hn : Fintype.card W ≤ Fintype.card V) (φ : W → V)
    (G : SimpleGraph V) (j₀ : ℕ) (hφ : IsFrame T U φ (FMS1.hProcess T G j₀)) (M : ℕ)
    (hM : ∀ H : SimpleGraph (U : Set W), T.induce (U : Set W) ≤ H →
      FMS1.runningTime (T.induce (U : Set W)) H ≤ M) :
    ∃ j, j₀ ≤ j ∧ j ≤ j₀ + M ∧
      (FMS1.hProcess T G j = FMS1.hProcess T G (j + 1) ∨
        ∃ x y ψ, x ≠ y ∧ ¬ (FMS1.hProcess T G j).Adj x y ∧
          IsCopyThrough T (FMS1.hProcess T G j) x y ψ ∧
          ψ '' (U : Set W) ≠ φ '' (U : Set W)) := by
  by_contra hno
  push Not at hno
  have hfr : ∀ i, IsFrame T U φ (FMS1.hProcess T G (j₀ + i)) := fun i =>
    hφ.mono (hProcess_monotone T G (Nat.le_add_right _ _))
  -- the transported graphs are the `T[U]`-process
  have hproc : ∀ i, i ≤ M + 1 →
      FMS1.hProcess (T.induce (U : Set W))
        ((FMS1.hProcess T G j₀).comap fun u : (U : Set W) => φ u) i =
      (FMS1.hProcess T G (j₀ + i)).comap fun u : (U : Set W) => φ u := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [hProcess_succ, ih (by omega), ← Nat.add_assoc, hProcess_succ]
      refine le_antisymm (hStep_induce_le_comap hU hn (hfr i)) fun u v huv => ?_
      by_cases hG : (FMS1.hProcess T G (j₀ + i)).Adj (φ u) (φ v)
      · exact le_hStep _ _ hG
      have huv' : (FMS1.hStep T (FMS1.hProcess T G (j₀ + i))).Adj (φ u) (φ v) := huv
      have hne : φ u ≠ φ v := huv'.ne
      obtain ⟨ψ, hψ⟩ := (hStep_adj_iff_copy T _ hne hG).1 huv'
      obtain ⟨u', v', hu, hv, h⟩ := exists_hStep_induce_of_copy hU (hfr i) hG hψ
        ((hno (j₀ + i) (by omega) (by omega)).2 _ _ ψ hne hG hψ)
      rwa [Subtype.ext (hφ.injective hu), Subtype.ext (hφ.injective hv)] at h
  -- the `T[U]`-process is stable at a time `t ≤ M`
  have ht := hM ((FMS1.hProcess T G j₀).comap fun u : (U : Set W) => φ u)
    fun a b hab => hφ.inner a a.2 b b.2 hab
  have hst := Nat.sInf_mem (FMS1.runningTime_set_nonempty (T.induce (U : Set W))
    ((FMS1.hProcess T G j₀).comap fun u : (U : Set W) => φ u))
  change FMS1.hProcess _ _ (FMS1.runningTime _ _) =
    FMS1.hProcess _ _ (FMS1.runningTime _ _ + 1) at hst
  generalize FMS1.runningTime (T.induce (U : Set W))
    ((FMS1.hProcess T G j₀).comap fun u : (U : Set W) => φ u) = t at ht hst
  obtain ⟨hch, hcop⟩ := hno (j₀ + t) (by omega) (by omega)
  -- but round `j₀ + t` of the `T`-process adds a pair inside `φ(U)`
  refine hch (le_antisymm (hProcess_monotone T G (Nat.le_succ _)) fun x y hxy => ?_)
  by_contra hG
  rw [hProcess_succ] at hxy
  obtain ⟨ψ, hψ⟩ := (hStep_adj_iff_copy T _ hxy.ne hG).1 hxy
  obtain ⟨u, v, hu, hv, h⟩ := exists_hStep_induce_of_copy hU (hfr t) hG hψ
    (hcop _ _ ψ hxy.ne hG hψ)
  rw [← hproc t (by omega), ← hProcess_succ, ← hst, hproc t (by omega)] at h
  apply hG
  rw [← hu, ← hv]
  exact h

end EveryCaterpillar
