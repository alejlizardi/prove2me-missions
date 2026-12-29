import EveryCaterpillar.Defs.Caterpillar

/-! The leaves of a caterpillar: every leaf hangs at exactly one spine vertex, and the two ends of the
spine have a leaf. -/

namespace EveryCaterpillar

open SimpleGraph

variable {W : Type*} [Finite W] {T : SimpleGraph W} {k : ℕ} {v : Fin k → W}

/-- A leaf hangs at exactly one spine vertex. -/
theorem spine_leaf_unique (h : IsSpine T v) (x : W) (hx : IsLeaf T x) : ∃! i, T.Adj (v i) x := by
  have z0 := (h.mem_range_iff (v ⟨0, h.one_le⟩)).1 ⟨_, rfl⟩
  have hne : x ≠ v ⟨0, h.one_le⟩ := fun e => z0 (e ▸ hx)
  obtain ⟨p⟩ := h.isTree.1.preconnected x (v ⟨0, h.one_le⟩)
  have hy : ∃ y, T.Adj x y := by
    cases p with
    | nil => exact absurd rfl hne
    | cons a _ => exact ⟨_, a⟩
  obtain ⟨y, hy⟩ := hy
  have hyl : ¬ IsLeaf T y := by
    intro hyl
    have cl : ∀ {a b} (q : T.Walk a b), a = x ∨ a = y → b = x ∨ b = y := by
      intro a b q
      induction q with
      | nil => exact id
      | cons ad _ ih =>
        rintro (rfl | rfl)
        · exact ih (Or.inr (hx ad hy))
        · exact ih (Or.inl (hyl ad hy.symm))
    rcases cl p (Or.inl rfl) with e | e
    · exact hne e.symm
    · exact z0 (e ▸ hyl)
  obtain ⟨i, rfl⟩ := (h.mem_range_iff y).2 hyl
  exact ⟨i, hy.symm, fun j hj => h.injective (hx hj.symm hy)⟩

/-- The first and the last spine vertex have a leaf (also when `k = 1`). -/
theorem spine_end_hairy (h : IsSpine T v) (e : Fin k) (he : e.val = 0 ∨ e.val + 1 = k) :
    1 ≤ leafCount T (v e) := by
  have hn := (h.mem_range_iff (v e)).1 ⟨_, rfl⟩
  rw [IsLeaf, Set.not_subsingleton_iff] at hn
  obtain ⟨a, ha, b, hb, hab⟩ := hn
  refine (Set.ncard_pos (Set.toFinite _)).2 ?_
  by_contra hc
  have key : ∀ x, T.Adj (v e) x → ∃ i, v i = x := fun x hx => by
    by_contra hx'
    exact hc ⟨x, hx, not_not.1 fun hl => hx' ((h.mem_range_iff x).2 hl)⟩
  obtain ⟨i, rfl⟩ := key a ha
  obtain ⟨j, rfl⟩ := key b hb
  have h1 := pathGraph_adj.1 ((h.adj_iff _ _).1 ha)
  have h2 := pathGraph_adj.1 ((h.adj_iff _ _).1 hb)
  have hi := i.isLt
  have hj := j.isLt
  exact hab (congrArg v (Fin.ext (by omega)))

end EveryCaterpillar
