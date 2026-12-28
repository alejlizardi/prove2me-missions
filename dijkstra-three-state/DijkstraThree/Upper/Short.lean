import DijkstraThree.Upper.FMinIff
import DijkstraThree.Upper.ZetaRange

namespace DijkstraThree.Up

theorem lets_cons_O (v : List Sym) : lets (.O :: v) = lets v := rfl
theorem lets_cons_L (v : List Sym) : lets (.L :: v) = .L :: lets v := rfl
theorem lets_cons_R (v : List Sym) : lets (.R :: v) = .R :: lets v := rfl

theorem lets_facts (w : List Sym) : (w.count .L : ℤ) = (lets w).count .L ∧
    (w.count .R : ℤ) = (lets w).count .R ∧ lr w = lr (lets w) ∧ fst w = fst (lets w) ∧
    lets (rest w) = rest (lets w) := by
  induction w with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons a w ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    cases a
    · rw [lets_cons_O, cLO, cRO, lr_O]; exact ⟨h1, h2, h3, h4, h5⟩
    · rw [lets_cons_L, cLL, cRL, lr_L, cLL, cRL, lr_L]
      exact ⟨by rw [h1], h2, by rw [h2, h3], rfl, rfl⟩
    · rw [lets_cons_R, cLR, cRR, lr_R, cLR, cRR, lr_R]
      exact ⟨h1, by rw [h2], h3, rfl, rfl⟩

theorem short_data {w l : List Sym} (h : lets w = l) {x : Sym} {p q r s : ℤ}
    (hl : fst l = x ∧ nL l = p ∧ nR l = q ∧ lr (rest l) = r ∧ 2 ≤ letters l ∧
      ((x = .L ∧ s = (1 + p - q) % 3) ∨ (x = .R ∧ s = (-1 + p - q) % 3))) :
    fst w = x ∧ nL w = p ∧ nR w = q ∧ lr (rest w) = r ∧ sMod w = s ∧
      nO w = (w.length : ℤ) - 1 - p - q ∧ IsSt w.length (tauW w) (nR w) (nO w) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hl
  have a := lets_facts w
  have b := lets_facts (rest w)
  rw [a.2.2.2.2, h] at b
  rw [h] at a
  have hw : 2 ≤ letters w := by unfold letters at h5 ⊢; omega
  have c := up_counts w (by omega)
  have f : fst w = x := a.2.2.2.1.trans h1
  have p' : nL w = p := b.1.trans h2
  have q' : nR w = q := b.2.1.trans h3
  refine ⟨f, p', q', b.2.2.1.trans h4, ?_, by omega, (up_zeta_range w).2 hw⟩
  rw [f, p', q'] at c
  rcases c.2.2.2.2.2.2 with ⟨u, v⟩ | ⟨u, v⟩ <;> rcases h6 with ⟨y, z⟩ | ⟨y, z⟩ <;> first
    | (rw [v, z]; done)
    | (rw [u] at y; cases y)

/-- The table of Section 6: lower bounds of `Φ` for the short words, each from one mark. The bounds for `LR`
and `RLRR` are weaker than in the source; they are what `up_phi_leg` needs. -/
theorem up_short {G : ℤ → ℤ → ℤ → ℤ → ℚ} (w : List Sym) (hG : GoodPot w.length G) :
    (lets w = [.R, .L] → 3 * (w.length : ℚ) - 7 ≤ Phi G w) ∧
    (lets w = [.L, .R] → (w.length : ℚ) - 1 ≤ Phi G w) ∧
    (lets w = [.R, .R] → -2 ≤ Phi G w) ∧
    (lets w = [.L, .L] → 5 * (w.length : ℚ) - 8 ≤ Phi G w) ∧
    (lets w = [.R, .L, .L] → 3 * (w.length : ℚ) - 8 ≤ Phi G w) ∧
    (lets w = [.L, .R, .L] → 7 * (w.length : ℚ) - 12 ≤ Phi G w) ∧
    (lets w = [.R, .L, .R] → 5 * (w.length : ℚ) - 9 ≤ Phi G w) ∧
    (lets w = [.R, .R, .L] → 5 * (w.length : ℚ) - 11 ≤ Phi G w) ∧
    (lets w = [.R, .L, .R, .R] → 7 * (w.length : ℚ) - 12 ≤ Phi G w) := by
  have hm : 1 ≤ nR w → ∃ z, 0 ≤ z ∧ IsMark (rest w) (nR w) z := by
    intro h
    obtain ⟨z, hz⟩ := mark_last (v := rest w) h
    exact ⟨z, (mark_bd hz).2.2.1, hz⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨f, p, q, r, s, o, st⟩ := short_data (x := .R) (p := 1) (q := 0) (r := 0) (s := 0) h (by decide)
    have t : tauW w = 1 := by unfold tauW; rw [f, s]; rfl
    have o' : nO w = (w.length : ℤ) - 2 := by omega
    rw [t, q, o'] at st
    have hF : FMin G w ≤ ((0 : ℤ) : ℚ) := by
      refine (up_fMin_le_iff G w _).2 ⟨-1, ?_, ?_⟩
      · exact .inl (by rw [t] <;> rfl)
      · rw [t, q, o']; push_cast; exact hG.q0 1 _ st
    push_cast at hF
    unfold Phi ref
    rw [r, p, q]
    polyi f s
  · intro h
    obtain ⟨f, p, q, r, s, o, st⟩ := short_data (x := .L) (p := 0) (q := 1) (r := 0) (s := 0) h (by decide)
    have t : tauW w = 0 := by unfold tauW; rw [f, s]; rfl
    have o' : nO w = (w.length : ℤ) - 2 := by omega
    rw [t, q, o'] at st
    have hF : FMin G w ≤ ((6 * (w.length : ℤ) - 10 : ℤ) : ℚ) := by
      refine (up_fMin_le_iff G w _).2 ⟨0, ?_, ?_⟩
      · exact .inl (by rw [t] <;> rfl)
      · rw [t, q, o']; push_cast; exact hG.LR
    push_cast at hF
    unfold Phi ref
    rw [r, p, q]
    polyi f s
  · intro h
    obtain ⟨f, p, q, r, s, o, st⟩ := short_data (x := .R) (p := 0) (q := 1) (r := 0) (s := 1) h (by decide)
    have t : tauW w = 3 := by unfold tauW; rw [f, s]; rfl
    have o' : nO w = (w.length : ℤ) - 2 := by omega
    rw [t, q, o'] at st
    have hF : FMin G w ≤ ((0 : ℤ) : ℚ) := by
      refine (up_fMin_le_iff G w _).2 ⟨-2, ?_, ?_⟩
      · obtain ⟨y, y0, hy⟩ := hm (by omega)
        exact .inr ⟨_, y, hy, by omega⟩
      · rw [t, q, o']; push_cast; exact hG.RR
    push_cast at hF
    unfold Phi ref
    rw [r, p, q]
    polyi f s
  · intro h
    obtain ⟨f, p, q, r, s, o, st⟩ := short_data (x := .L) (p := 1) (q := 0) (r := 0) (s := 2) h (by decide)
    have t : tauW w = 1 := by unfold tauW; rw [f, s]; rfl
    have o' : nO w = (w.length : ℤ) - 2 := by omega
    rw [t, q, o'] at st
    have hF : FMin G w ≤ ((0 : ℤ) : ℚ) := by
      refine (up_fMin_le_iff G w _).2 ⟨-1, ?_, ?_⟩
      · exact .inl (by rw [t] <;> rfl)
      · rw [t, q, o']; push_cast; exact hG.q0 1 _ st
    push_cast at hF
    unfold Phi ref
    rw [r, p, q]
    polyi f s
  · intro h
    obtain ⟨f, p, q, r, s, o, st⟩ := short_data (x := .R) (p := 2) (q := 0) (r := 0) (s := 1) h (by decide)
    have t : tauW w = 3 := by unfold tauW; rw [f, s]; rfl
    have o' : nO w = (w.length : ℤ) - 3 := by omega
    rw [t, q, o'] at st
    have hF : FMin G w ≤ ((0 : ℤ) : ℚ) := by
      refine (up_fMin_le_iff G w _).2 ⟨-3, ?_, ?_⟩
      · exact .inl (by rw [t] <;> rfl)
      · rw [t, q, o']; push_cast; exact hG.q0 3 _ st
    push_cast at hF
    unfold Phi ref
    rw [r, p, q]
    polyi f s
  · intro h
    obtain ⟨f, p, q, r, s, o, st⟩ := short_data (x := .L) (p := 1) (q := 1) (r := 0) (s := 1) h (by decide)
    have t : tauW w = 2 := by unfold tauW; rw [f, s]; rfl
    have o' : nO w = (w.length : ℤ) - 3 := by omega
    rw [t, q, o'] at st
    have hF : FMin G w ≤ ((0 : ℤ) : ℚ) := by
      refine (up_fMin_le_iff G w _).2 ⟨-1, ?_, ?_⟩
      · obtain ⟨y, y0, hy⟩ := hm (by omega)
        exact .inr ⟨_, y, hy, by omega⟩
      · rw [t, q, o']; push_cast; exact hG.three
    push_cast at hF
    unfold Phi ref
    rw [r, p, q]
    polyi f s
  · intro h
    obtain ⟨f, p, q, r, s, o, st⟩ := short_data (x := .R) (p := 1) (q := 1) (r := 1) (s := 2) h (by decide)
    have t : tauW w = 2 := by unfold tauW; rw [f, s]; rfl
    have o' : nO w = (w.length : ℤ) - 3 := by omega
    rw [t, q, o'] at st
    have hF : FMin G w ≤ ((0 : ℤ) : ℚ) := by
      refine (up_fMin_le_iff G w _).2 ⟨-1, ?_, ?_⟩
      · obtain ⟨y, y0, hy⟩ := hm (by omega)
        exact .inr ⟨_, y, hy, by omega⟩
      · rw [t, q, o']; push_cast; exact hG.three
    push_cast at hF
    unfold Phi ref
    rw [r, p, q]
    polyi f s
  · intro h
    obtain ⟨f, p, q, r, s, o, st⟩ := short_data (x := .R) (p := 1) (q := 1) (r := 0) (s := 2) h (by decide)
    have t : tauW w = 2 := by unfold tauW; rw [f, s]; rfl
    have o' : nO w = (w.length : ℤ) - 3 := by omega
    rw [t, q, o'] at st
    have hF : FMin G w ≤ ((0 : ℤ) : ℚ) := by
      refine (up_fMin_le_iff G w _).2 ⟨-1, ?_, ?_⟩
      · obtain ⟨y, y0, hy⟩ := hm (by omega)
        exact .inr ⟨_, y, hy, by omega⟩
      · rw [t, q, o']; push_cast; exact hG.three
    push_cast at hF
    unfold Phi ref
    rw [r, p, q]
    polyi f s
  · intro h
    obtain ⟨f, p, q, r, s, o, st⟩ := short_data (x := .R) (p := 1) (q := 2) (r := 2) (s := 1) h (by decide)
    have t : tauW w = 3 := by unfold tauW; rw [f, s]; rfl
    have o' : nO w = (w.length : ℤ) - 4 := by omega
    rw [t, q, o'] at st
    have hF : FMin G w ≤ ((1 : ℤ) : ℚ) := by
      refine (up_fMin_le_iff G w _).2 ⟨-1, ?_, ?_⟩
      · obtain ⟨y, y0, hy⟩ := hm (by omega)
        exact .inr ⟨_, y, hy, by omega⟩
      · rw [t, q, o']; push_cast; exact hG.RLRR
    push_cast at hF
    unfold Phi ref
    rw [r, p, q]
    polyi f s

end DijkstraThree.Up
