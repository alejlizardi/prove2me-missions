import DijkstraThree.Upper.PhiStep
import DijkstraThree.Upper.Short
import DijkstraThree.Upper.PredRR

namespace DijkstraThree.Up

theorem one_facts {u : List Sym} (h : letters u = 1) :
    (lets u = [.L] ∧ wPos u ≤ (u.length : ℤ) - 1) ∨ (lets u = [.R] ∧ wPos u ≤ 0) := by
  obtain ⟨k, l, rfl | rfl⟩ := letters_eq_one u h
  · left
    obtain ⟨a, b, c⟩ := zero_facts (letters_holes k)
    obtain ⟨a', b', c'⟩ := zero_facts (letters_holes l)
    refine ⟨by rw [lets_append, lets_cons_L, c, c']; rfl, ?_⟩
    rw [wPos_append, wPos, a, b, a']; simp [Sym.sgn]; omega
  · right
    obtain ⟨a, b, c⟩ := zero_facts (letters_holes k)
    obtain ⟨a', b', c'⟩ := zero_facts (letters_holes l)
    refine ⟨by rw [lets_append, lets_cons_R, c, c']; rfl, ?_⟩
    rw [wPos_append, wPos, a, b, a']; simp [Sym.sgn]

/-- The last step: from an illegitimate word to a legitimate one, `Φ(w) ≥ weight + Pos(w')`. -/
theorem up_phi_leg {G : ℤ → ℤ → ℤ → ℤ → ℚ} {e : Event} {W0 : ℤ} {w w' : List Sym}
    (hG : GoodPot w.length G) (hN : 8 ≤ w.length) (h : WStepE e W0 w w')
    (hw : ¬ LegitW w) (hw' : LegitW w') : (W0 : ℚ) + wPos w' ≤ Phi G w := by
  have hl2 : 2 ≤ letters w := by
    by_contra h0; exact hw (.inl (by omega))
  have hlen := (step_length_sMod h).1
  have hNq : (8 : ℚ) ≤ w.length := by exact_mod_cast hN
  obtain ⟨sRL, sLR, sRR, sLL, sRLL, sLRL, sRLR, sRRL, sRLRR⟩ := up_short w hG
  by_cases h2' : 2 ≤ letters w'
  · have h5 := up_phi_step hG h hl2 h2'
    have hG' : GoodPot w'.length G := by rw [hlen]; exact hG
    obtain ⟨tRL, tLR, tRR, -⟩ := up_short w' hG'
    rw [hlen] at tRL tLR
    rcases hw' with h0 | ⟨h0, u, hu | hu⟩
    · omega
    · have hu0 : letters u = 0 := by
        rw [hu, letters_append] at h0; have : letters [.R, .L] = 2 := rfl; omega
      obtain ⟨a, b, c⟩ := zero_facts hu0
      have h6 := tRL (by rw [hu, lets_append, c]; rfl)
      have hp : wPos w' = -1 := by rw [hu, wPos_append, a, b]; rfl
      rw [hp]; push_cast; linarith
    · have hu1 : letters u = 1 := by
        rw [hu, letters_append] at h0; have : letters [.R] = 1 := rfl; omega
      obtain ⟨k, l, hk | hk⟩ := letters_eq_one u hu1
      · obtain ⟨a, b, c⟩ := zero_facts (letters_holes k)
        obtain ⟨a', b', c'⟩ := zero_facts (letters_holes l)
        have h6 := tLR (by rw [hu, hk, lets_append, lets_append, lets_cons_L, c, c']; rfl)
        have hp : wPos w' = l + 1 := by
          rw [hu, hk, List.append_assoc, wPos_append, a, b, List.cons_append, wPos, wPos_append, a', b']
          simp [Sym.sgn, wPos]
        have hn : k + l + 2 = w.length := by rw [← hlen, hu, hk]; simp; omega
        have hn' : (k : ℚ) + l + 2 = w.length := by exact_mod_cast hn
        have : (0 : ℚ) ≤ k := by positivity
        rw [hp]; push_cast; linarith
      · obtain ⟨a, b, c⟩ := zero_facts (letters_holes k)
        obtain ⟨a', b', c'⟩ := zero_facts (letters_holes l)
        have h6 := tRR (by rw [hu, hk, lets_append, lets_append, lets_cons_R, c, c']; rfl)
        have hp : wPos w' = -(l + 1) := by
          rw [hu, hk, List.append_assoc, wPos_append, a, b, List.cons_append, wPos, wPos_append, a', b']
          simp [Sym.sgn, wPos]
        rcases Nat.eq_zero_or_pos l with h7 | h7
        · obtain ⟨h8, h9⟩ := up_pred_RR h (u := holes k) (by rw [hu, hk, h7]; simp [holes])
            (letters_holes k) hw
          have h10 := sRLRR h9
          rw [hp, h8, h7]; push_cast; linarith
        · have : (1 : ℚ) ≤ l := by exact_mod_cast h7
          rw [hp]; push_cast; linarith
  · cases h with
    | moveR u v =>
      simp only [letters_append, letters_O, letters_R] at hl2 h2'; omega
    | moveL u v =>
      simp only [letters_append, letters_O, letters_L] at hl2 h2'; omega
    | B v => simp only [letters_L, letters_R] at hl2 h2'; omega
    | E u hs =>
      simp only [letters_append, letters_O, letters_L, letters_nil] at hl2 h2'; omega
    | F u hs =>
      simp only [letters_append, letters_R, letters_L, letters_nil] at hl2 h2'; omega
    | A u v =>
      simp only [letters_append, letters_O, letters_R] at h2'
      obtain ⟨a, b, c⟩ := zero_facts (by omega : letters u = 0)
      obtain ⟨a', b', c'⟩ := zero_facts (by omega : letters v = 0)
      have h6 := sLL (by rw [lets_append, lets_cons_L, lets_cons_L, c, c']; rfl)
      have hp : wPos (u ++ .R :: .O :: v) = -(v.length + 1) := by
        rw [wPos_append, a, b, wPos, wPos, a']; simp [Sym.sgn]
      have hn : (v.length : ℚ) + 2 ≤ ((u ++ .L :: .L :: v).length : ℕ) := by
        have : v.length + 2 ≤ (u ++ .L :: .L :: v).length := by simp
        exact_mod_cast this
      rw [hp]; push_cast at *; linarith
    | C u v =>
      simp only [letters_append, letters_O, letters_L] at h2'
      obtain ⟨a, b, c⟩ := zero_facts (by omega : letters u = 0)
      obtain ⟨a', b', c'⟩ := zero_facts (by omega : letters v = 0)
      have h6 := sRR (by rw [lets_append, lets_cons_R, lets_cons_R, c, c']; rfl)
      have hp : wPos (u ++ .O :: .L :: v) = v.length := by
        rw [wPos_append, a, b, wPos, wPos, a']; simp [Sym.sgn]
      have hv : 1 ≤ v.length := by
        rcases v with _ | ⟨x, v⟩
        · refine absurd (.inr ⟨?_, u ++ [.R], .inr (by simp)⟩) hw
          simp only [letters_append, letters_R, letters_nil]; omega
        · simp
      have hv' : (1 : ℚ) ≤ v.length := by exact_mod_cast hv
      rw [hp]; push_cast; linarith
    | D u v =>
      simp only [letters_append, letters_O] at h2'
      have hp : wPos (u ++ .O :: .O :: v) = wPos u + bal u * (v.length + 2) + wPos v := by
        rw [wPos_append, wPos, wPos]; simp [Sym.sgn]; ring_nf; simp
      have h1 : letters (u ++ .O :: .O :: v) = letters u + letters v := by
        simp only [letters_append, letters_O]
      have hls : lets (u ++ .R :: .L :: v) = lets u ++ .R :: .L :: lets v := by
        rw [lets_append, lets_cons_R, lets_cons_L]
      have hlo : lets (u ++ .O :: .O :: v) = lets u ++ lets v := by
        rw [lets_append, lets_cons_O, lets_cons_O]
      rcases Nat.eq_zero_or_pos (letters u) with hu | hu
      · obtain ⟨a, b, c⟩ := zero_facts hu
        rcases Nat.eq_zero_or_pos (letters v) with hv | hv
        · obtain ⟨a', b', c'⟩ := zero_facts hv
          have h6 := sRL (by rw [hls, c, c']; rfl)
          rw [hp, a, b, a']; push_cast at *; linarith
        · rcases one_facts (by omega : letters (u ++ .O :: .O :: v) = 1) with ⟨d, e⟩ | ⟨d, e⟩
          · rw [hlo, c, List.nil_append] at d
            have h6 := sRLL (by rw [hls, c, d]; rfl)
            rw [hlen] at e
            have e' : (wPos (u ++ .O :: .O :: v) : ℚ) ≤ ((u ++ .R :: .L :: v).length : ℕ) - 1 := by
              exact_mod_cast e
            push_cast at *; linarith
          · rw [hlo, c, List.nil_append] at d
            have h6 := sRLR (by rw [hls, c, d]; rfl)
            have e' : (wPos (u ++ .O :: .O :: v) : ℚ) ≤ 0 := by exact_mod_cast e
            push_cast at *; linarith
      · obtain ⟨a', b', c'⟩ := zero_facts (by omega : letters v = 0)
        rcases one_facts (by omega : letters (u ++ .O :: .O :: v) = 1) with ⟨d, e⟩ | ⟨d, e⟩
        · rw [hlo, c', List.append_nil] at d
          have h6 := sLRL (by rw [hls, c', d]; rfl)
          rw [hlen] at e
          have e' : (wPos (u ++ .O :: .O :: v) : ℚ) ≤ ((u ++ .R :: .L :: v).length : ℕ) - 1 := by
            exact_mod_cast e
          push_cast at *; linarith
        · rw [hlo, c', List.append_nil] at d
          have h6 := sRRL (by rw [hls, c', d]; rfl)
          have e' : (wPos (u ++ .O :: .O :: v) : ℚ) ≤ 0 := by exact_mod_cast e
          push_cast at *; linarith

end DijkstraThree.Up
