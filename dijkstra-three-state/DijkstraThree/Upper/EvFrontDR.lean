import DijkstraThree.Upper.WordTools

namespace DijkstraThree.Up

/-- Lemma 3, D at the front when the next letter is an R. -/
theorem up_ev_frontDR {u v w w' : List Sym} (hu : letters u = 0) (hv : fst v = .R)
    (hw : w = u ++ .R :: .L :: v) (hw' : w' = u ++ .O :: .O :: v)
    {ζ2' : ℤ} (hz : IsZeta w' ζ2') :
    tauW w' = tauW w ∧ nR w' = nR w - 1 ∧ nO w' = nO w + 2 ∧
      Pot.c w.length (tauW w) (nR w) (nO w) + 3 * nO w + 3 ≤ cost w w' 0 ∧
      ∃ ζ2, IsZeta w ζ2 ∧ ζ2' ≤ ζ2 := by
  obtain ⟨k, hk, -⟩ := word_split v (letters_of_fst (by rw [hv]; decide))
  rw [hv] at hk
  have hs : sMod w' = sMod w := by subst hw hw'; exact (step_length_sMod (.D u v)).2
  have h3 := s3 w
  have hu' : letters (u ++ .O :: .O :: holes k) = 0 := by rw [letters_append, hu, letters_O, letters_O, letters_holes]
  have e : w' = (u ++ .O :: .O :: holes k) ++ .R :: rest v := by
    rw [hw']
    conv_lhs => rw [hk]
    simp
  obtain ⟨f1, r1, p1, q1, h1, n1⟩ := fro hu (.inr rfl) (.L :: v)
  obtain ⟨f2, r2, p2, q2, h2, n2⟩ := fro hu' (.inr rfl) (rest v)
  rw [← e] at f2 r2 p2 q2 h2 n2
  rw [← hw] at f1 r1 p1 q1 h1 n1
  have hO : ((u ++ .O :: .O :: holes k : List Sym).count .O : ℤ) = u.count .O + (k + 2) := by
    have := (hol k []).2.2.1
    rw [List.append_nil] at this
    rw [List.count_append, Nat.cast_add, cOO, cOO, this, cnil]; ring
  have hv' := len_eq (rest v)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hol k (.R :: rest v)
  rw [← hk] at a1 a2 a3 a4 a5 a6
  cnt
  have ht : 1 ≤ tauW w ∧ tauW w' = tauW w := by
    unfold tauW; rw [f1, f2, hs]; rcases h3 with h | h | h <;> rw [h] <;> decide
  have b1 : (0 : ℚ) ≤ u.count .O := by positivity
  have b2 : (0 : ℚ) ≤ (rest v).count .O := by positivity
  have b3 : (0 : ℚ) ≤ (rest v).count .R := by positivity
  have b4 : (0 : ℚ) ≤ (rest v).count .L := by positivity
  have b5 : (0 : ℚ) ≤ k := by positivity
  refine ⟨ht.2, by omega, by omega, ?_, ?_⟩
  · unfold cost ref tauW
    rw [f1, f2, r1, r2, hs, p1, p2, q1, q2, n1, n2, h1, hO, lr_L, a1, a2, a3, a4, a5, hv']
    rcases h3 with h | h | h <;> polyi f1 h
  rcases hz with h0 | ⟨i, z, hm, h0⟩
  · refine ⟨_, .inr ⟨1, (rest v).count .O, ?_, rfl⟩, by omega⟩
    rw [r1, isMark_L, a6]; exact .inl ⟨rfl, rfl⟩
  · rw [r2] at hm
    refine ⟨_, .inr ⟨i + 1, z, ?_, rfl⟩, by omega⟩
    rw [r1, isMark_L, a6]; exact .inr (mark_mk hm (by ring) rfl)

end DijkstraThree.Up
