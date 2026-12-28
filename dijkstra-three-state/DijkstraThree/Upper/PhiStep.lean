import DijkstraThree.Upper.EvMove
import DijkstraThree.Upper.EvAIn
import DijkstraThree.Upper.EvCIn
import DijkstraThree.Upper.EvDIn
import DijkstraThree.Upper.EvE
import DijkstraThree.Upper.EvF
import DijkstraThree.Upper.EvB12
import DijkstraThree.Upper.EvB0
import DijkstraThree.Upper.EvFrontC
import DijkstraThree.Upper.EvFrontA
import DijkstraThree.Upper.EvFrontDL
import DijkstraThree.Upper.EvFrontDR
import DijkstraThree.Upper.FMinIff
import DijkstraThree.Upper.ZetaRange

namespace DijkstraThree.Up

theorem phi_close (G : ℤ → ℤ → ℤ → ℤ → ℚ) {W0 : ℤ} {w w' : List Sym} (hl : w'.length = w.length)
    (H : ∀ ζ', IsZeta w' ζ' → ∃ ζ2, IsZeta w ζ2 ∧ G (tauW w) (nR w) (nO w) ζ2 ≤
      cost w w' W0 + G (tauW w') (nR w') (nO w') ζ') :
    (W0 : ℚ) + Phi G w' ≤ Phi G w := by
  obtain ⟨ζ', hz, hf⟩ := (up_fMin_le_iff G w' _).1 le_rfl
  obtain ⟨ζ, h1, h2⟩ := H _ hz
  have := (up_fMin_le_iff G w _).2 ⟨ζ, h1, h2⟩
  unfold Phi; rw [hl]; unfold cost at this; linarith

theorem lets_split (a b : Sym) (u v : List Sym) :
    letters (u ++ a :: b :: v) = letters u + letters [a, b] + letters v := by
  simp only [letters, List.count_append, List.count_cons, List.count_nil]; omega

theorem fst_of (v : List Sym) (h : 1 ≤ letters v) : fst v = .L ∨ fst v = .R := by
  rcases (up_counts v h).2.2.2.2.2.2 with h | h <;> simp [h.1]

/-- `Φ(w) ≥ weight + Φ(w')` for every step between words with at least two letters, for every `G` with
`GoodPot`. -/
theorem up_phi_step {G : ℤ → ℤ → ℤ → ℤ → ℚ} {e : Event} {W0 : ℤ} {w w' : List Sym}
    (hG : GoodPot w.length G) (h : WStepE e W0 w w')
    (hw : 2 ≤ letters w) (hw' : 2 ≤ letters w') : (W0 : ℚ) + Phi G w' ≤ Phi G w := by
  have hl := (step_length_sMod h).1
  have s := (up_zeta_range w).2 hw
  have s' := (up_zeta_range w').2 hw'
  have hr := (up_zeta_range w).1
  apply phi_close G hl
  intro ζ' hz
  have r' := (up_zeta_range w').1 _ hz
  rw [hl] at s'
  cases h with
  | moveR u v =>
    obtain ⟨a, b, c, d, ζ, hζ, h⟩ := up_ev_move (.moveR u v) hz
    rw [a, b, c] at r' ⊢
    exact ⟨ζ, hζ, by rw [d, zero_add]; exact hG.mono _ _ _ _ _ s (hr _ hζ) r' h⟩
  | moveL u v =>
    obtain ⟨a, b, c, d, ζ, hζ, h⟩ := up_ev_move (.moveL u v) hz
    rw [a, b, c] at r' ⊢
    exact ⟨ζ, hζ, by rw [d, zero_add]; exact hG.mono _ _ _ _ _ s (hr _ hζ) r' h⟩
  | A u v =>
    rcases Nat.eq_zero_or_pos (letters u) with hu | hu
    · obtain ⟨a0, a, b, c, g, d, ζ, hζ, h⟩ := up_ev_frontA hu rfl rfl hz
      rw [a, b, c] at r' s' ⊢
      exact ⟨ζ, hζ, (hG.frontA _ _ _ _ _ a0 s (hr _ hζ) s' r' h).trans (by push_cast; linarith)⟩
    · obtain ⟨a, b, c, ζ, hζ, h⟩ := up_ev_A hu rfl rfl hz
      rw [a, b, c] at r' s' ⊢
      rcases h with ⟨h, d⟩ | ⟨z, rfl, rfl, h0, h1, d⟩
      · exact ⟨ζ, hζ, (hG.A_half _ _ _ _ _ s (hr _ hζ) s' r' h).trans (by linarith)⟩
      · exact ⟨_, hζ, (hG.A_full _ _ _ _ s h0 (hr _ hζ) s' r').trans (by gcongr)⟩
  | C u v =>
    rcases Nat.eq_zero_or_pos (letters u) with hu | hu
    · have hv : 1 ≤ letters v := by
        rw [lets_split, hu] at hw'; simp [letters] at hw' ⊢; omega
      obtain ⟨a0, a, b, c, hζ, h1, z, h0, hzz, d⟩ := up_ev_frontC hu hv rfl rfl hz
      rw [a, b, c] at r' s' ⊢
      exact ⟨_, hζ, (hG.frontC _ _ _ _ z s (hr _ hζ) a0 h1 h0 hzz s' r').trans (by gcongr)⟩
    · obtain ⟨a, b, c, d, ζ, hζ, h⟩ := up_ev_C hu rfl rfl hz
      rw [a, b, c] at r' s' ⊢
      exact ⟨ζ, hζ, (hG.C _ _ _ _ _ s (hr _ hζ) s' r' h).trans (by gcongr)⟩
  | D u v =>
    rcases Nat.eq_zero_or_pos (letters u) with hu | hu
    · have hv : 1 ≤ letters v := by
        rw [lets_split, hu] at hw'; simp [letters] at hw' ⊢; omega
      rcases fst_of v hv with hv | hv
      · obtain ⟨a0, a, b, c, d, ζ, hζ, h⟩ := up_ev_frontDL hu hv rfl rfl hz
        rw [a, b, c] at r' s' ⊢
        exact ⟨ζ, hζ, (hG.frontDL _ _ _ _ _ a0 s (hr _ hζ) s' r' h).trans (by gcongr)⟩
      · obtain ⟨a, b, c, d, ζ, hζ, h⟩ := up_ev_frontDR hu hv rfl rfl hz
        rw [a, b, c] at r' s' ⊢
        exact ⟨ζ, hζ, (hG.frontDR _ _ _ _ _ s (hr _ hζ) s' r' h).trans (by gcongr)⟩
    · obtain ⟨a, b, c, d, ζ, hζ, h⟩ := up_ev_D hu rfl rfl hz
      rw [a, b, c] at r' s' ⊢
      exact ⟨ζ, hζ, (hG.D _ _ _ _ _ s (hr _ hζ) s' r' h).trans (by gcongr)⟩
  | B v =>
    by_cases hs : sMod (.L :: v) = 0
    · obtain ⟨a0, a, b, c, d, ζ, hζ, h0, h1, h2⟩ := up_ev_B0 hs rfl rfl hz
      have r := hr _ hζ
      rw [a, b, c] at r' s' ⊢
      rw [a0] at s r
      refine ⟨ζ, hζ, ?_⟩
      rw [a0, d]
      exact hG.B0 _ _ _ _ s r s' r' h1
    · obtain ⟨a, b, c, d, ζ, hζ, h⟩ := up_ev_B12 hs rfl rfl hz
      rw [a, b, c] at r' ⊢
      exact ⟨ζ, hζ, by rw [d, zero_add]; exact hG.mono _ _ _ _ _ s (hr _ hζ) r' h.le⟩
  | E u hs =>
    have hu : 1 ≤ letters u := by simp [letters] at hw ⊢; omega
    obtain ⟨a, b, c, d, ζ, hζ, h⟩ := up_ev_E hu hs rfl rfl hz
    subst h
    rw [a, b, c] at r' s' ⊢
    exact ⟨ζ, hζ, by rw [d, zero_add]; exact hG.E _ _ _ _ s (hr _ hζ) s' r'⟩
  | F u hs =>
    have hu : 1 ≤ letters u := by simp [letters] at hw ⊢; omega
    obtain ⟨a0, a, b, c, d, ζ, hζ, h⟩ := up_ev_F hu hs rfl rfl hz
    rw [a, b, c] at r' s' ⊢
    exact ⟨ζ, hζ, by rw [d]; exact hG.F _ _ _ _ _ a0 s (hr _ hζ) s' r' h⟩

end DijkstraThree.Up
