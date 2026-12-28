import DijkstraThree.Word.Count

namespace DijkstraThree

/-- The number of enabled machines below the top. -/
def enLow (w : List Sym) : ℕ := enFront w + enMid w

theorem enLow_O (w : List Sym) : enLow (.O :: w) = enLow w := by
  rcases w with _ | ⟨_ | _ | _, w⟩ <;> simp [enLow, enFront, enMid]

theorem enLow_L (w : List Sym) : enLow (.L :: w) = 1 + enLow w := by
  rcases w with _ | ⟨_ | _ | _, w⟩ <;> simp [enLow, enFront, enMid]

theorem enLow_RL (w : List Sym) : enLow (.R :: .L :: w) = 1 + enLow w := by
  rw [← enLow_L]; simp [enLow, enFront, enMid]

theorem enLow_RO (w : List Sym) : enLow (.R :: .O :: w) = 1 + enLow w := by
  rw [← enLow_O w]; simp [enLow, enFront, enMid]

theorem enLow_RR (w : List Sym) : enLow (.R :: .R :: w) = 1 + enLow (.R :: w) := by
  simp [enLow, enFront, enMid]

theorem enLow_nil : enLow [] = 0 := rfl

theorem enLow_R : enLow [.R] = 0 := rfl

/-- `k` holes. -/
abbrev holes (k : ℕ) : List Sym := List.replicate k .O

theorem enLow_holes (k : ℕ) (w : List Sym) : enLow (holes k ++ w) = enLow w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [holes, List.replicate_succ, List.cons_append, enLow_O, ih]

theorem enLow_eq_zero (w : List Sym) (h : enLow w = 0) :
    ∃ k, w = holes k ∨ w = holes k ++ [.R] := by
  induction w with
  | nil => exact ⟨0, .inl rfl⟩
  | cons a w ih =>
    cases a with
    | O =>
      rw [enLow_O] at h
      obtain ⟨k, rfl | rfl⟩ := ih h
      · exact ⟨k + 1, .inl rfl⟩
      · exact ⟨k + 1, .inr rfl⟩
    | L => rw [enLow_L] at h; omega
    | R =>
      rcases w with _ | ⟨_ | _ | _, w⟩
      · exact ⟨0, .inr rfl⟩
      · rw [enLow_RO] at h; omega
      · rw [enLow_RL] at h; omega
      · rw [enLow_RR] at h; omega

theorem enLow_eq_one (w : List Sym) (h : enLow w = 1) :
    ∃ k t, w = holes k ++ t ∧ ((∃ z, enLow z = 0 ∧ (t = .L :: z ∨ t = .R :: .O :: z ∨
      t = .R :: .L :: z)) ∨ t = [.R, .R]) := by
  induction w with
  | nil => cases h
  | cons a w ih =>
    cases a with
    | O =>
      rw [enLow_O] at h
      obtain ⟨k, t, rfl, ht⟩ := ih h
      exact ⟨k + 1, t, rfl, ht⟩
    | L => rw [enLow_L] at h; exact ⟨0, _, rfl, .inl ⟨w, by omega, .inl rfl⟩⟩
    | R =>
      rcases w with _ | ⟨_ | _ | _, w⟩
      · cases h
      · rw [enLow_RO] at h; exact ⟨0, _, rfl, .inl ⟨w, by omega, .inr (.inl rfl)⟩⟩
      · rw [enLow_RL] at h; exact ⟨0, _, rfl, .inl ⟨w, by omega, .inr (.inr rfl)⟩⟩
      · rw [enLow_RR] at h
        obtain ⟨k, hk | hk⟩ := enLow_eq_zero (.R :: w) (by omega)
        · rcases k with _ | k <;> simp [holes, List.replicate_succ] at hk
        · rcases k with _ | k
          · simp [holes] at hk; subst hk; exact ⟨0, _, rfl, .inr rfl⟩
          · simp [holes, List.replicate_succ] at hk

theorem letters_append (u w : List Sym) : letters (u ++ w) = letters u + letters w := by
  simp only [letters, List.count_append]; omega

theorem letters_O (w : List Sym) : letters (.O :: w) = letters w := by simp [letters]
theorem letters_L (w : List Sym) : letters (.L :: w) = letters w + 1 := by
  simp [letters]; omega
theorem letters_R (w : List Sym) : letters (.R :: w) = letters w + 1 := by
  simp [letters]; omega
theorem letters_nil : letters [] = 0 := rfl
theorem letters_holes (k : ℕ) : letters (holes k) = 0 := by
  simp [letters, holes, List.count_replicate]
theorem bal_holes (k : ℕ) : bal (holes k) = 0 := by
  simp [bal, holes, Sym.sgn]

theorem letters_eq_zero (w : List Sym) (h : letters w = 0) : ∃ k, w = holes k := by
  induction w with
  | nil => exact ⟨0, rfl⟩
  | cons a w ih =>
    cases a with
    | O => rw [letters_O] at h; obtain ⟨k, rfl⟩ := ih h; exact ⟨k + 1, rfl⟩
    | L => rw [letters_L] at h; omega
    | R => rw [letters_R] at h; omega

theorem letters_eq_one (w : List Sym) (h : letters w = 1) :
    ∃ k l, w = holes k ++ .L :: holes l ∨ w = holes k ++ .R :: holes l := by
  induction w with
  | nil => cases h
  | cons a w ih =>
    cases a with
    | O =>
      rw [letters_O] at h
      obtain ⟨k, l, rfl | rfl⟩ := ih h
      · exact ⟨k + 1, l, .inl rfl⟩
      · exact ⟨k + 1, l, .inr rfl⟩
    | L =>
      rw [letters_L] at h; obtain ⟨l, rfl⟩ := letters_eq_zero w (by omega)
      exact ⟨0, l, .inl rfl⟩
    | R =>
      rw [letters_R] at h; obtain ⟨l, rfl⟩ := letters_eq_zero w (by omega)
      exact ⟨0, l, .inr rfl⟩

theorem holes_succ (k : ℕ) : holes (k + 1) = holes k ++ [.O] := List.replicate_succ'

/-- `enTop` of a word with a known last entry. -/
theorem enTop_snoc (u : List Sym) (a : Sym) : enTop (u ++ [a]) =
    if (a = .O ∧ (bal u + a.sgn) % 3 = 0) ∨ (a = .R ∧ (bal u + a.sgn) % 3 = 2) then 1 else 0 := by
  simp [enTop, sMod, bal_append, bal_cons, bal_nil]

theorem enCount_eq (w : List Sym) : enCount w = enLow w + enTop w := rfl

/-- If no machine below the top is enabled, then the top is. -/
theorem enTop_of_enLow (w : List Sym) (hw : w ≠ []) (h : enLow w = 0) :
    enTop w = 1 ∧ letters w ≤ 1 := by
  obtain ⟨k, rfl | rfl⟩ := enLow_eq_zero w h
  · rcases k with _ | k
    · exact absurd rfl hw
    · refine ⟨?_, by rw [letters_holes]; omega⟩
      rw [holes_succ, enTop_snoc, bal_holes]; rfl
  · refine ⟨by rw [enTop_snoc, bal_holes]; rfl, ?_⟩
    rw [letters_append, letters_holes, letters_R, letters_nil]

theorem enCount_eq_one (w : List Sym) (hw : w ≠ []) : enCount w = 1 ↔ letters w ≤ 1 ∨
    (letters w = 2 ∧ ∃ u : List Sym, w = u ++ [.R, .L] ∨ w = u ++ [.R]) := by
  rw [enCount_eq]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos (enLow w) with h0 | h0
    · exact .inl (enTop_of_enLow w hw h0).2
    have ht : enTop w = 0 := by omega
    obtain ⟨k, t, rfl, ⟨z, hz, rfl | rfl | rfl⟩ | rfl⟩ := enLow_eq_one w (by omega)
    · obtain ⟨l, rfl | rfl⟩ := enLow_eq_zero z hz
      · left; simp [letters_append, letters_holes, letters_L]
      · right
        exact ⟨by simp [letters_append, letters_holes, letters_L, letters_R, letters_nil],
          holes k ++ .L :: holes l, .inr (by simp)⟩
    · obtain ⟨l, rfl | rfl⟩ := enLow_eq_zero z hz
      · left; simp [letters_append, letters_holes, letters_R, letters_O]
      · right
        exact ⟨by simp [letters_append, letters_holes, letters_O, letters_R, letters_nil],
          holes k ++ .R :: .O :: holes l, .inr (by simp)⟩
    · obtain ⟨l, rfl | rfl⟩ := enLow_eq_zero z hz
      · rcases l with _ | l
        · right
          exact ⟨by simp [letters_append, letters_holes, letters_L, letters_R, letters_nil],
            holes k, .inl rfl⟩
        · exfalso
          rw [holes_succ, show holes k ++ .R :: .L :: (holes l ++ [.O]) =
            (holes k ++ .R :: .L :: holes l) ++ [.O] by simp, enTop_snoc] at ht
          simp [bal_append, bal_cons, bal_holes, Sym.sgn] at ht
      · exfalso
        rw [show holes k ++ .R :: .L :: (holes l ++ [.R]) =
          (holes k ++ .R :: .L :: holes l) ++ [.R] by simp, enTop_snoc] at ht
        simp [bal_append, bal_cons, bal_holes, Sym.sgn] at ht
    · right
      exact ⟨by simp [letters_append, letters_holes, letters_R, letters_nil],
        holes k ++ [.R], .inr (by simp)⟩
  · have low0 : ∀ l, enLow (holes l) = 0 := fun l => by
      have := enLow_holes l []; rwa [List.append_nil] at this
    rintro (h | ⟨h, u, rfl | rfl⟩)
    · rcases Nat.eq_zero_or_pos (letters w) with h0 | h0
      · obtain ⟨k, rfl⟩ := letters_eq_zero w h0
        rw [(enTop_of_enLow _ hw (low0 k)).1, low0]
      · obtain ⟨k, l, rfl | rfl⟩ := letters_eq_one w (by omega)
        · rw [enLow_holes, enLow_L, low0]
          rcases l with _ | l
          · rw [show holes k ++ Sym.L :: holes 0 = holes k ++ [.L] from rfl, enTop_snoc]; simp
          · rw [holes_succ, show holes k ++ .L :: (holes l ++ [.O]) =
              (holes k ++ .L :: holes l) ++ [.O] by simp, enTop_snoc]
            simp [bal_append, bal_cons, bal_holes, Sym.sgn]
        · rcases l with _ | l
          · have h1 : enLow (holes k ++ .R :: holes 0) = 0 := by rw [enLow_holes]; rfl
            rw [(enTop_of_enLow _ hw h1).1, h1]
          · rw [enLow_holes, show Sym.R :: holes (l + 1) = .R :: .O :: holes l from rfl, enLow_RO,
              low0, show holes k ++ .R :: .O :: holes l = holes k ++ .R :: holes (l + 1) from rfl,
              holes_succ, show holes k ++ .R :: (holes l ++ [.O]) =
              (holes k ++ .R :: holes l) ++ [.O] by simp, enTop_snoc]
            simp [bal_append, bal_cons, bal_holes, Sym.sgn]
    · rw [letters_append, letters_R, letters_L, letters_nil] at h
      obtain ⟨k, rfl⟩ := letters_eq_zero u (by omega)
      rw [enLow_holes, enLow_RL, enLow_nil, show holes k ++ [.R, .L] = (holes k ++ [.R]) ++ [.L] by
        simp, enTop_snoc]
      simp
    · rw [letters_append, letters_R, letters_nil] at h
      obtain ⟨k, l, rfl | rfl⟩ := letters_eq_one u (by omega)
      · rw [enTop_snoc, List.append_assoc, enLow_holes, List.cons_append, enLow_L, enLow_holes,
          enLow_R]
        simp [bal_append, bal_cons, bal_holes, Sym.sgn]
      · have h1 : enLow (.R :: (holes l ++ [.R])) = 1 := by
          rcases l with _ | l
          · rfl
          · rw [show Sym.R :: (holes (l + 1) ++ [.R]) = .R :: .O :: (holes l ++ [.R]) from rfl,
              enLow_RO, enLow_holes, enLow_R]
        rw [enTop_snoc, List.append_assoc, enLow_holes, List.cons_append, h1]
        simp [bal_append, bal_cons, bal_holes, Sym.sgn]

theorem word_ne_nil {n : ℕ} (hn : 3 ≤ n) (x : Config n) : word x ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [word] at this
  omega

/-- Lemma 1, sharpened to an equivalence: a configuration is legitimate exactly if its word has at
most one letter, or has two letters and ends in `RL` or in `R`. -/
theorem legit_iff_word {n : ℕ} (hn : 3 ≤ n) (x : Config n) :
    Legit x ↔ letters (word x) ≤ 1 ∨
      (letters (word x) = 2 ∧ ∃ u : List Sym, word x = u ++ [.R, .L] ∨ word x = u ++ [.R]) := by
  rw [← enCount_eq_one _ (word_ne_nil hn x), ← card_enabled hn, Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi, hu⟩
    refine ⟨i, Finset.ext fun j => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hu j, fun e => e ▸ hi⟩
  · rintro ⟨i, hi⟩
    have h : ∀ j, Enabled x j ↔ j = i := fun j => by
      have := Finset.ext_iff.1 hi j
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using this
    exact ⟨i, (h i).2 rfl, fun j hj => (h j).1 hj⟩

end DijkstraThree
