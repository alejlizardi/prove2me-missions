/-
# Claim B: G^t has a perfect matching (REACH §3, via Mathlib's `SimpleGraph.tutte`)

For every deleted set U we show that G^t − U has at most |U| + 1 components (`comps_le`); with |V(G^t)| =
2n − 2 even, parity then excludes a Tutte violator (`not_violator`).

The count is REACH §3's, phrased with representatives instead of "segments" and "merges":
* a **start** is a surviving copy that is t or whose parent (one step towards t on its line) is deleted;
  every surviving copy is joined to a start by walking towards t (`walk_to_start`);
* **t ∉ U** (REACH Case 1): the starts other than t inject into U via the parent: ≤ |U| + 1 starts;
* **t ∈ U** (REACH Case 2, both sub-cases at once): with a = #deleted P-copies, b = #deleted V-copies ≠ t,
  - the P-starts are ≤ a + 2, the V-starts ≤ b + 2 (t has ≤ 2 children per line);
  - representatives R_A = P-starts ∪ {V-starts whose position has no surviving P-copy}: a V-start with a
    surviving P-copy is joined to the P-line by its rung. The second set has ≤ a + 1 elements (position 0, or
    a deleted P-copy) — this is REACH's "b + 1 ≤ a + 1" count;
  - symmetrically R_B = V-starts ∪ {P-starts whose V-copy is deleted}, second set ≤ b ("a + 1 ≤ b");
  - components ≤ min(|R_A|, |R_B|) ≤ a + b + 2 ≤ |U| + 1 by arithmetic (omega).
-/
import RhoMinLean.Lines
import RhoMinLean.TutteLink

namespace RhoMin

open SimpleGraph

variable {n : ℕ} (σ : Equiv.Perm (Fin n)) {t : Fin n}

theorem walk_to_start (ht0 : t.val ≠ 0) (U : Finset (SV t)) :
    ∀ k (x : SV t), dst σ t x.1 = k → x ∉ U → ∃ r, r ∉ U ∧ (r = tv t ∨ par σ ht0 r ∈ U) ∧
      Relation.ReflTransGen (RelOut (Gt σ t) U) r x ∧ (tv t ∈ U → r.1.2 = x.1.2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro x hk hxU
  by_cases hx : x = tv t
  · exact ⟨x, hxU, Or.inl hx, .refl, fun _ => rfl⟩
  by_cases hp : par σ ht0 x ∈ U
  · exact ⟨x, hxU, Or.inr hp, .refl, fun _ => rfl⟩
  obtain ⟨r, hrU, hr, hrel, hflag⟩ := ih _ (hk ▸ par_dst σ ht0 x hx) (par σ ht0 x) rfl hp
  refine ⟨r, hrU, hr, hrel.tail ⟨(par_adj σ ht0 x hx).symm, hp, hxU⟩, fun htU => ?_⟩
  rw [hflag htU]
  have hpt : par σ ht0 x ≠ tv t := fun e => hp (e ▸ htU)
  cases hb : x.1.2
  · rcases par_flag_false σ ht0 x hb with h | h
    · exact h
    · exact absurd h hpt
  · exact par_flag_true σ ht0 x hb

/-- The rung between the two copies of a position. -/
theorem rung_adj (x y : SV t) (hpos : x.1.1 = y.1.1) (hfl : x.1.2 ≠ y.1.2) : (Gt σ t).Adj x y :=
  Or.inl ⟨hpos, hfl⟩

theorem comps_le (ht0 : t.val ≠ 0) (U : Finset (SV t)) :
    ((⊤ : (Gt σ t).Subgraph).deleteVerts ↑U).coe.oddComponents.ncard ≤ U.card + 1 := by
  classical
  have walk := fun x hx => walk_to_start σ ht0 U _ x rfl hx
  set starts := Finset.univ.filter (fun r : SV t => r ∉ U ∧ (r = tv t ∨ par σ ht0 r ∈ U)) with hst
  have mem_starts : ∀ r, r ∈ starts ↔ r ∉ U ∧ (r = tv t ∨ par σ ht0 r ∈ U) := by
    intro r; simp [hst]
  by_cases htU : tv t ∈ U
  · ----- REACH Case 2: t ∈ U
    have hneU : ∀ x, x ∉ U → x ≠ tv t := fun x hx e => hx (e ▸ htU)
    have hparU : ∀ x ∈ starts, par σ ht0 x ∈ U := by
      intro x hx
      obtain ⟨hxU, h⟩ := (mem_starts x).1 hx
      rcases h with h | h
      · exact absurd h (hneU x hxU)
      · exact h
    set SP := starts.filter (fun r => r.1.2 = false) with hSP
    set SVs := starts.filter (fun r => r.1.2 = true) with hSVs
    set PU := U.filter (fun z : SV t => z.1.2 = false) with hPU
    set VU := (U.filter (fun z : SV t => z.1.2 = true)).erase (tv t) with hVU
    have hU : PU.card + VU.card + 1 ≤ U.card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := U) (fun z : SV t => z.1.2 = false)
      have h2 : U.filter (fun z : SV t => ¬ z.1.2 = false) = U.filter (fun z : SV t => z.1.2 = true) := by
        ext z; simp
      have h3 : tv t ∈ U.filter (fun z : SV t => z.1.2 = true) := by
        simp only [Finset.mem_filter]; exact ⟨htU, rfl⟩
      have h4 := Finset.card_erase_of_mem h3
      have h5 : 0 < (U.filter (fun z : SV t => z.1.2 = true)).card := Finset.card_pos.2 ⟨_, h3⟩
      rw [h2] at h1; rw [hVU, hPU]; omega
    -- P-starts and V-starts
    have hSPc : SP.card ≤ PU.card + 2 := by
      have hsub : SP ⊆ SP.filter (fun x => x.1.2 = false ∧ par σ ht0 x = tv t ∧ x ≠ tv t) ∪
          SP.filter (fun x => par σ ht0 x ≠ tv t) := by
        intro x hx
        have hx' := hx
        rw [hSP, Finset.mem_filter] at hx'
        have hxne := hneU x ((mem_starts x).1 hx'.1).1
        by_cases h : par σ ht0 x = tv t
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, hx'.2, h, hxne⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h⟩)
      have h1 := card_tchildren σ ht0 SP false
      have h2 : (SP.filter (fun x => par σ ht0 x ≠ tv t)).card ≤ PU.card := by
        refine Finset.card_le_card_of_injOn (par σ ht0) ?_ ?_
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_filter, hSP, Finset.mem_filter] at hx
          rw [Finset.mem_coe, hPU, Finset.mem_filter]
          refine ⟨hparU x hx.1.1, ?_⟩
          rcases par_flag_false σ ht0 x hx.1.2 with h | h
          · exact h
          · exact absurd h hx.2
        · intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_filter, hSP, Finset.mem_filter] at hx hy
          exact par_inj σ ht0 x y (hneU x ((mem_starts x).1 hx.1.1).1)
            (hneU y ((mem_starts y).1 hy.1.1).1) hxy hx.2
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    have hSVc : SVs.card ≤ VU.card + 2 := by
      have hsub : SVs ⊆ SVs.filter (fun x => x.1.2 = true ∧ par σ ht0 x = tv t ∧ x ≠ tv t) ∪
          SVs.filter (fun x => par σ ht0 x ≠ tv t) := by
        intro x hx
        have hx' := hx
        rw [hSVs, Finset.mem_filter] at hx'
        have hxne := hneU x ((mem_starts x).1 hx'.1).1
        by_cases h : par σ ht0 x = tv t
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, hx'.2, h, hxne⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h⟩)
      have h1 := card_tchildren σ ht0 SVs true
      have h2 : (SVs.filter (fun x => par σ ht0 x ≠ tv t)).card ≤ VU.card := by
        refine Finset.card_le_card_of_injOn (par σ ht0) ?_ ?_
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_filter, hSVs, Finset.mem_filter] at hx
          rw [Finset.mem_coe, hVU, Finset.mem_erase, Finset.mem_filter]
          exact ⟨hx.2, hparU x hx.1.1, par_flag_true σ ht0 x hx.1.2⟩
        · intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_filter, hSVs, Finset.mem_filter] at hx hy
          exact par_inj σ ht0 x y (hneU x ((mem_starts x).1 hx.1.1).1)
            (hneU y ((mem_starts y).1 hy.1.1).1) hxy hx.2
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    -- the "dead" starts
    set YA := SVs.filter (fun r => r.1.1.val = 0 ∨ ∃ z ∈ U, z.1 = (r.1.1, false)) with hYA
    set XB := SP.filter (fun r => ∃ z ∈ U, z.1 = (r.1.1, true)) with hXB
    let o : Fin n := ⟨0, by have := t.isLt; omega⟩
    have hYAc : YA.card ≤ PU.card + 1 := by
      have h1 : YA.card ≤ (insert o (PU.image (fun z => z.1.1))).card := by
        refine Finset.card_le_card_of_injOn (fun r : SV t => r.1.1) ?_ ?_
        · intro r hr
          rw [Finset.mem_coe, hYA, Finset.mem_filter] at hr
          rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_image]
          rcases hr.2 with h | ⟨z, hzU, hz⟩
          · exact Or.inl (Fin.ext h)
          · refine Or.inr ⟨z, ?_, by rw [hz]⟩
            rw [hPU, Finset.mem_filter]; exact ⟨hzU, by rw [hz]⟩
        · intro r hr r' hr' h
          rw [Finset.mem_coe, hYA, Finset.mem_filter, hSVs, Finset.mem_filter] at hr hr'
          exact Subtype.ext (Prod.ext h (hr.1.2.trans hr'.1.2.symm))
      exact h1.trans ((Finset.card_insert_le _ _).trans (by
        have := Finset.card_image_le (s := PU) (f := fun z : SV t => z.1.1); omega))
    have hXBc : XB.card ≤ VU.card := by
      have h1 : XB.card ≤ (VU.image (fun z => z.1.1)).card := by
        refine Finset.card_le_card_of_injOn (fun r : SV t => r.1.1) ?_ ?_
        · intro r hr
          rw [Finset.mem_coe, hXB, Finset.mem_filter, hSP, Finset.mem_filter] at hr
          obtain ⟨⟨hrs, _⟩, z, hzU, hz⟩ := hr
          have hrt := pos_ne_of_ne_tv (hneU r ((mem_starts r).1 hrs).1)
          rw [Finset.mem_coe, Finset.mem_image]
          refine ⟨z, ?_, by rw [hz]⟩
          rw [hVU, Finset.mem_erase, Finset.mem_filter]
          refine ⟨?_, hzU, by rw [hz]⟩
          intro e; apply hrt
          have := congrArg (fun x : SV t => x.1.1) e
          simp only [hz] at this; simpa [tv] using this
        · intro r hr r' hr' h
          rw [Finset.mem_coe, hXB, Finset.mem_filter, hSP, Finset.mem_filter] at hr hr'
          exact Subtype.ext (Prod.ext h (hr.1.2.trans hr'.1.2.symm))
      exact h1.trans Finset.card_image_le
    -- R_A covers
    have hA := odd_le_of_reps (Gt σ t) U (SP ∪ YA) (by
      intro x hx
      obtain ⟨r, hrU, hr, hrel, hfl⟩ := walk x hx
      have hrs : r ∈ starts := (mem_starts r).2 ⟨hrU, hr⟩
      cases hxb : x.1.2
      · refine ⟨r, Finset.mem_union_left _ ?_, hrU, hrel⟩
        rw [hSP, Finset.mem_filter]; exact ⟨hrs, (hfl htU).trans hxb⟩
      · have hrb : r.1.2 = true := (hfl htU).trans hxb
        by_cases hd : r.1.1.val = 0 ∨ ∃ z ∈ U, z.1 = (r.1.1, false)
        · refine ⟨r, Finset.mem_union_right _ ?_, hrU, hrel⟩
          rw [hYA, Finset.mem_filter, hSVs, Finset.mem_filter]; exact ⟨⟨hrs, hrb⟩, hd⟩
        · push Not at hd
          have hrt := pos_ne_of_ne_tv (hneU r hrU)
          let z : SV t := ⟨(r.1.1, false), Or.inr ⟨hd.1, hrt⟩⟩
          have hzU : z ∉ U := fun h => hd.2 z h rfl
          obtain ⟨r', hr'U, hr', hrel', hfl'⟩ := walk z hzU
          refine ⟨r', Finset.mem_union_left _ ?_, hr'U, ?_⟩
          · rw [hSP, Finset.mem_filter]; exact ⟨(mem_starts r').2 ⟨hr'U, hr'⟩, hfl' htU⟩
          · refine (hrel'.tail ⟨rung_adj σ z r rfl (by simp [z, hrb]), hzU, hrU⟩).trans hrel)
    have hB := odd_le_of_reps (Gt σ t) U (SVs ∪ XB) (by
      intro x hx
      obtain ⟨r, hrU, hr, hrel, hfl⟩ := walk x hx
      have hrs : r ∈ starts := (mem_starts r).2 ⟨hrU, hr⟩
      cases hxb : x.1.2
      · have hrb : r.1.2 = false := (hfl htU).trans hxb
        by_cases hd : ∃ z ∈ U, z.1 = (r.1.1, true)
        · refine ⟨r, Finset.mem_union_right _ ?_, hrU, hrel⟩
          rw [hXB, Finset.mem_filter, hSP, Finset.mem_filter]; exact ⟨⟨hrs, hrb⟩, hd⟩
        · push Not at hd
          let w : SV t := ⟨(r.1.1, true), Or.inl rfl⟩
          have hwU : w ∉ U := fun h => hd w h rfl
          obtain ⟨r', hr'U, hr', hrel', hfl'⟩ := walk w hwU
          refine ⟨r', Finset.mem_union_left _ ?_, hr'U, ?_⟩
          · rw [hSVs, Finset.mem_filter]; exact ⟨(mem_starts r').2 ⟨hr'U, hr'⟩, hfl' htU⟩
          · refine (hrel'.tail ⟨rung_adj σ w r rfl (by simp [w, hrb]), hwU, hrU⟩).trans hrel
      · refine ⟨r, Finset.mem_union_left _ ?_, hrU, hrel⟩
        rw [hSVs, Finset.mem_filter]; exact ⟨hrs, (hfl htU).trans hxb⟩)
    have hA' := Finset.card_union_le SP YA
    have hB' := Finset.card_union_le SVs XB
    omega
  · ----- REACH Case 1: t ∉ U
    have hc := odd_le_of_reps (Gt σ t) U starts (by
      intro x hx
      obtain ⟨r, hrU, hr, hrel, -⟩ := walk x hx
      exact ⟨r, (mem_starts r).2 ⟨hrU, hr⟩, hrU, hrel⟩)
    have hsub : starts ⊆ insert (tv t) (starts.erase (tv t)) := by
      intro x hx
      by_cases h : x = tv t
      · exact Finset.mem_insert.2 (Or.inl h)
      · exact Finset.mem_insert.2 (Or.inr (Finset.mem_erase.2 ⟨h, hx⟩))
    have h2 : (starts.erase (tv t)).card ≤ U.card := by
      have key : ∀ x ∈ starts.erase (tv t), x ≠ tv t ∧ par σ ht0 x ∈ U := by
        intro x hx
        obtain ⟨hne, hxs⟩ := Finset.mem_erase.1 hx
        obtain ⟨_, h⟩ := (mem_starts x).1 hxs
        exact ⟨hne, h.resolve_left hne⟩
      refine Finset.card_le_card_of_injOn (par σ ht0) ?_ ?_
      · intro x hx; exact (key x hx).2
      · intro x hx y hy hxy
        exact par_inj σ ht0 x y (key x hx).1 (key y hy).1 hxy
          (fun e => htU (e ▸ (key x hx).2))
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega

theorem card_SV (ht0 : t.val ≠ 0) : Fintype.card (SV t) + 2 = 2 * n := by
  rw [Fintype.card_subtype]
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n × Bool))) (Ok t)
  let o : Fin n := ⟨0, by have := t.isLt; omega⟩
  have hot : o ≠ t := fun e => ht0 (by rw [← e])
  have h2 : (Finset.univ : Finset (Fin n × Bool)).filter (fun p => ¬ Ok t p) =
      {(o, false), (t, false)} := by
    ext ⟨v, b⟩
    simp only [Ok, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    cases b <;> simp [o, Fin.ext_iff]; omega
  rw [h2, Finset.card_pair (by simp [hot])] at h1
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h1
  have e : (Finset.univ.filter (fun x => Ok t x)).card = (Finset.univ.filter (Ok t)).card := rfl
  omega

/-- **Claim B.** G^t has a perfect matching. -/
theorem claimB (ht0 : t.val ≠ 0) : ∃ M : (Gt σ t).Subgraph, M.IsPerfectMatching := by
  classical
  rw [SimpleGraph.tutte]
  intro u
  have heven : Even (Fintype.card (SV t)) := ⟨n - 1, by have := card_SV (t := t) ht0; omega⟩
  have := not_violator (Gt σ t) u.toFinset heven (comps_le σ ht0 u.toFinset)
  rwa [Set.coe_toFinset] at this

end RhoMin
