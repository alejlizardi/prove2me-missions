import DijkstraThree.Upper.Defs
import DijkstraThree.Word.StepInv
import DijkstraThree.Word.Legit
import Mathlib.Tactic

/-!
# Word-level tools for the events: counts, marks and `LR` of concatenations
-/

namespace DijkstraThree.Up

theorem cOO (v : List Sym) : (((.O :: v).count .O : ℕ) : ℤ) = v.count .O + 1 := by simp
theorem cOL (v : List Sym) : (((.L :: v).count .O : ℕ) : ℤ) = v.count .O := by simp
theorem cOR (v : List Sym) : (((.R :: v).count .O : ℕ) : ℤ) = v.count .O := by simp
theorem cLO (v : List Sym) : (((.O :: v).count .L : ℕ) : ℤ) = v.count .L := by simp
theorem cLL (v : List Sym) : (((.L :: v).count .L : ℕ) : ℤ) = v.count .L + 1 := by simp
theorem cLR (v : List Sym) : (((.R :: v).count .L : ℕ) : ℤ) = v.count .L := by simp
theorem cRO (v : List Sym) : (((.O :: v).count .R : ℕ) : ℤ) = v.count .R := by simp
theorem cRL (v : List Sym) : (((.L :: v).count .R : ℕ) : ℤ) = v.count .R := by simp
theorem cRR (v : List Sym) : (((.R :: v).count .R : ℕ) : ℤ) = v.count .R + 1 := by simp
theorem cnil (a : Sym) : ((([] : List Sym).count a : ℕ) : ℤ) = 0 := by simp
theorem lcons (a : Sym) (v : List Sym) : (((a :: v).length : ℕ) : ℤ) = v.length + 1 := by simp
theorem lnil : ((([] : List Sym).length : ℕ) : ℤ) = 0 := by simp
theorem lr_nil : lr [] = 0 := rfl
theorem lr_O (v : List Sym) : lr (.O :: v) = lr v := rfl
theorem lr_L (v : List Sym) : lr (.L :: v) = v.count .R + lr v := rfl
theorem lr_R (v : List Sym) : lr (.R :: v) = lr v := rfl

theorem len_eq (v : List Sym) : (v.length : ℤ) = v.count .L + v.count .R + v.count .O := by
  induction v with
  | nil => simp
  | cons a v ih => cases a <;> simp only [cOO, cOL, cOR, cLO, cLL, cLR, cRO, cRL, cRR, lcons] <;> omega

theorem lr_append (u t : List Sym) :
    lr (u ++ t) = lr u + lr t + (u.count .L : ℤ) * t.count .R := by
  induction u with
  | nil => simp [lr]
  | cons a u ih =>
    cases a <;> simp only [List.cons_append, lr_O, lr_L, lr_R, ih, cLO, cLL, cLR,
      List.count_append] <;> push_cast <;> ring

theorem isMark_nil {i z : ℤ} : IsMark [] i z ↔ False := by
  constructor
  · rintro ⟨v1, v2, h, -⟩; simp at h
  · exact False.elim

theorem isMark_O {v : List Sym} {i z : ℤ} : IsMark (.O :: v) i z ↔ IsMark v i z := by
  constructor
  · rintro ⟨_ | ⟨b, v1⟩, v2, h, hi, hz⟩
    · simp at h
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact ⟨v1, v2, h, by rw [hi, cRO], hz⟩
  · rintro ⟨v1, v2, rfl, hi, hz⟩
    exact ⟨.O :: v1, v2, rfl, by rw [hi, cRO], hz⟩

theorem isMark_L {v : List Sym} {i z : ℤ} : IsMark (.L :: v) i z ↔ IsMark v i z := by
  constructor
  · rintro ⟨_ | ⟨b, v1⟩, v2, h, hi, hz⟩
    · simp at h
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact ⟨v1, v2, h, by rw [hi, cRL], hz⟩
  · rintro ⟨v1, v2, rfl, hi, hz⟩
    exact ⟨.L :: v1, v2, rfl, by rw [hi, cRL], hz⟩

theorem isMark_R {v : List Sym} {i z : ℤ} :
    IsMark (.R :: v) i z ↔ (i = 1 ∧ z = v.count .O) ∨ IsMark v (i - 1) z := by
  constructor
  · rintro ⟨_ | ⟨b, v1⟩, v2, h, hi, hz⟩
    · simp only [List.nil_append, List.cons.injEq, true_and] at h
      subst h; left; simpa using ⟨hi, hz⟩
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact .inr ⟨v1, v2, h, by rw [hi, cRR]; ring, hz⟩
  · rintro (⟨rfl, rfl⟩ | ⟨v1, v2, rfl, hi, hz⟩)
    · exact ⟨[], v, rfl, by simp, rfl⟩
    · exact ⟨.R :: v1, v2, rfl, by rw [cRR]; omega, hz⟩

theorem mark_mk {v : List Sym} {i z i' z' : ℤ} (h : IsMark v i z) (hi : i' = i) (hz : z' = z) :
    IsMark v i' z' := by subst hi hz; exact h

theorem isMark_append {u t : List Sym} {i z : ℤ} :
    IsMark (u ++ t) i z ↔ IsMark u i (z - t.count .O) ∨ IsMark t (i - u.count .R) z := by
  induction u generalizing i with
  | nil => simp [isMark_nil]
  | cons a u ih =>
    cases a
    · simp only [List.cons_append, isMark_O, ih, cRO]
    · simp only [List.cons_append, isMark_L, ih, cRL]
    · simp only [List.cons_append, isMark_R, ih, cRR, List.count_append, Nat.cast_add]
      rw [show i - ((u.count .R : ℤ) + 1) = i - 1 - u.count .R by ring, or_assoc]
      have : z = (u.count .O : ℤ) + t.count .O ↔ z - t.count .O = u.count .O := by
        constructor <;> intro h <;> linarith
      rw [this]

theorem mark_bd {v : List Sym} {i z : ℤ} (h : IsMark v i z) :
    1 ≤ i ∧ i ≤ v.count .R ∧ 0 ≤ z ∧ z ≤ v.count .O := by
  obtain ⟨v1, v2, rfl, rfl, rfl⟩ := h
  simp only [List.count_append, Nat.cast_add, cRR, cOR]
  omega

theorem mark_last {v : List Sym} (h : 1 ≤ (v.count .R : ℤ)) : ∃ z, IsMark v (v.count .R) z := by
  induction v with
  | nil => simp at h
  | cons a v ih =>
    cases a
    · simp only [isMark_O, cRO] at *; exact ih h
    · simp only [isMark_L, cRL] at *; exact ih h
    · simp only [isMark_R, cRR] at *
      rcases Nat.eq_zero_or_pos (v.count .R) with h0 | h0
      · exact ⟨_, .inl ⟨by omega, rfl⟩⟩
      · obtain ⟨z, hz⟩ := ih (by omega)
        exact ⟨z, .inr (mark_mk hz (by ring) rfl)⟩

theorem mark_first {v : List Sym} (h : 1 ≤ (v.count .R : ℤ)) : ∃ z, IsMark v 1 z := by
  induction v with
  | nil => simp at h
  | cons a v ih =>
    cases a
    · simp only [isMark_O, cRO] at *; exact ih h
    · simp only [isMark_L, cRL] at *; exact ih h
    · exact ⟨_, isMark_R.2 (.inl ⟨rfl, rfl⟩)⟩

/-- The holes, the first letter and the rest. -/
theorem word_split (w : List Sym) (h : 1 ≤ letters w) :
    ∃ k, w = holes k ++ fst w :: rest w ∧ (fst w = .L ∨ fst w = .R) := by
  induction w with
  | nil => simp [letters] at h
  | cons a w ih =>
    cases a
    · rw [letters_O] at h
      obtain ⟨k, h1, h2⟩ := ih h
      exact ⟨k + 1, congrArg (Sym.O :: ·) h1, h2⟩
    · exact ⟨0, rfl, .inl rfl⟩
    · exact ⟨0, rfl, .inr rfl⟩

theorem fst_rest_front (u t : List Sym) (hu : letters u = 0) :
    fst (u ++ t) = fst t ∧ rest (u ++ t) = rest t := by
  obtain ⟨k, rfl⟩ := letters_eq_zero u hu
  clear hu
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih => exact ih

theorem fst_rest_in (u t : List Sym) (hu : 1 ≤ letters u) :
    fst (u ++ t) = fst u ∧ rest (u ++ t) = rest u ++ t := by
  induction u with
  | nil => simp [letters] at hu
  | cons a u ih =>
    cases a
    · rw [letters_O] at hu; exact ih hu
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

theorem zero_counts {u : List Sym} (hu : letters u = 0) :
    (u.count .L : ℤ) = 0 ∧ (u.count .R : ℤ) = 0 := by
  unfold letters at hu; omega

/-- Numbers of `u ++ x :: t` when `u` has no letter and `x` is one. -/
theorem fro {u : List Sym} (hu : letters u = 0) {x : Sym} (hx : x = .L ∨ x = .R) (t : List Sym) :
    fst (u ++ x :: t) = x ∧ rest (u ++ x :: t) = t ∧ nL (u ++ x :: t) = t.count .L ∧
      nR (u ++ x :: t) = t.count .R ∧ nO (u ++ x :: t) = u.count .O + t.count .O ∧
      ((u ++ x :: t).length : ℤ) = 1 + u.count .O + t.length := by
  obtain ⟨h1, h2⟩ := fst_rest_front u (x :: t) hu
  have h3 := zero_counts hu
  have h4 := len_eq u
  have h5 : fst (x :: t) = x ∧ rest (x :: t) = t := by rcases hx with rfl | rfl <;> exact ⟨rfl, rfl⟩
  rw [h5.1] at h1; rw [h5.2] at h2
  refine ⟨h1, h2, by rw [nL, h2], by rw [nR, h2], ?_, ?_⟩
  · rw [nO, List.count_append, Nat.cast_add]
    rcases hx with rfl | rfl
    · rw [cOL]
    · rw [cOR]
  · rw [List.length_append, Nat.cast_add, lcons]; omega

theorem up_counts' (w : List Sym) (hw : 1 ≤ letters w) :
    1 + nL w + nR w + nO w = w.length := by
  obtain ⟨k, h, hx⟩ := word_split w hw
  have h1 := fro (letters_holes k) hx (rest w)
  rw [← h] at h1
  have := len_eq (rest w)
  omega

/-- Numbers of `u ++ t` when `u` has a letter. -/
theorem ins {u : List Sym} (hu : 1 ≤ letters u) (t : List Sym) :
    fst (u ++ t) = fst u ∧ nL (u ++ t) = nL u + t.count .L ∧ nR (u ++ t) = nR u + t.count .R ∧
      nO (u ++ t) = nO u + t.count .O ∧
      lr (rest (u ++ t)) = lr (rest u) + lr t + nL u * t.count .R ∧
      ((u ++ t).length : ℤ) = 1 + nL u + nR u + nO u + t.length ∧
      ∀ i z, IsMark (rest (u ++ t)) i z ↔
        IsMark (rest u) i (z - t.count .O) ∨ IsMark t (i - nR u) z := by
  obtain ⟨h1, h2⟩ := fst_rest_in u t hu
  have h3 := up_counts' u hu
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [nL, h2]
  · simp [nR, h2]
  · simp [nO]
  · rw [h2, lr_append]; rfl
  · rw [List.length_append, Nat.cast_add]; omega
  · intro i z; rw [h2, isMark_append]; rfl

theorem rest_O_le (w : List Sym) : ((rest w).count .O : ℤ) ≤ nO w := by
  unfold nO
  induction w with
  | nil => simp [rest]
  | cons a w ih =>
    cases a
    · rw [cOO]; have : rest (.O :: w) = rest w := rfl
      rw [this]; omega
    · rw [cOL]; exact le_rfl
    · rw [cOR]; exact le_rfl

theorem markr_bd {w : List Sym} {i z : ℤ} (h : IsMark (rest w) i z) :
    1 ≤ i ∧ i ≤ nR w ∧ 0 ≤ z ∧ z ≤ nO w := by
  have := mark_bd h
  have := rest_O_le w
  unfold nR; omega

theorem nn (w : List Sym) : 0 ≤ nL w ∧ 0 ≤ nR w ∧ 0 ≤ nO w := by
  unfold nL nR nO; omega

theorem s3 (w : List Sym) : sMod w = 0 ∨ sMod w = 1 ∨ sMod w = 2 := by unfold sMod; omega

theorem bal_eq (w : List Sym) : bal w = w.count .L - w.count .R := by
  induction w with
  | nil => simp [bal]
  | cons a w ih =>
    rw [bal_cons, ih]
    cases a <;> simp only [cLO, cLL, cLR, cRO, cRL, cRR, Sym.sgn] <;> ring

theorem fst_LR {w : List Sym} (h : 1 ≤ letters w) : fst w = .L ∨ fst w = .R := by
  obtain ⟨k, -, h⟩ := word_split w h; exact h

theorem letters_of_fst {w : List Sym} (h : fst w ≠ .O) : 1 ≤ letters w := by
  by_contra h0
  have := (fst_rest_front w [] (by omega)).1
  rw [List.append_nil] at this
  exact h this

theorem tau_bd (w : List Sym) : 0 ≤ tauW w ∧ tauW w ≤ 3 := by
  unfold tauW tau
  cases fst w <;> rcases s3 w with h | h | h <;> simp [h]

/-- Evaluate counts, lengths, `LR` and marks of explicit lists, everywhere. -/
macro "cnt" : tactic => `(tactic| simp only [cOO, cOL, cOR, cLO, cLL, cLR, cRO, cRL, cRR, cnil, lcons,
  lnil, lr_nil, lr_O, lr_L, lr_R, isMark_nil, isMark_O, isMark_L, isMark_R, add_zero, zero_add, or_false] at *)

/-- A word starting with `k` holes. -/
theorem hol (k : ℕ) (t : List Sym) :
    ((holes k ++ t).count .L : ℤ) = t.count .L ∧ ((holes k ++ t).count .R : ℤ) = t.count .R ∧
      ((holes k ++ t).count .O : ℤ) = k + t.count .O ∧ lr (holes k ++ t) = lr t ∧
      ((holes k ++ t).length : ℤ) = k + t.length ∧
      ∀ i z, IsMark (holes k ++ t) i z ↔ IsMark t i z := by
  induction k with
  | zero => simp [holes]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    have e : holes (k + 1) ++ t = .O :: (holes k ++ t) := rfl
    rw [e]
    simp only [cLO, cRO, cOO, lr_O, lcons, isMark_O]
    refine ⟨h1, h2, by push_cast; omega, h4, by push_cast; omega, h6⟩

/-- Close an inequality of costs once first letter and `s` are numbers. -/
macro "polyi" hx:ident h:ident : tactic => `(tactic| (
  simp only [$hx:ident, $h:ident, Wref, theta, front, gRef, tau, Pot.c, reduceIte, Int.reduceEq, one_ne_zero,
    OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, reduceCtorEq]
  push_cast
  linarith))

/-- Close an equation of costs once first letter and `s` are numbers. -/
macro "poly" hx:ident h:ident : tactic => `(tactic| (
  simp only [$hx:ident, $h:ident, Wref, theta, front, gRef, tau, Pot.c, reduceIte, Int.reduceEq, one_ne_zero,
    OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, reduceCtorEq]
  push_cast
  ring))

end DijkstraThree.Up
