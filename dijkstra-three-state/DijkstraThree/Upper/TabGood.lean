import DijkstraThree.Upper.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! # Soundness of the table check: `GoodPot` -/

namespace DijkstraThree.Up

theorem isStB_iff (N τ q h : ℤ) : isStB N τ q h = true ↔ IsSt N τ q h := by
  simp only [isStB, IsSt, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- The digit of a table. -/
def dg (T : List (List (List ℕ))) (τ q h ζ : ℤ) : ℤ := digit (tabRow T τ q h) (ζ + τ)

theorem lineOk_spec {T : List (List (List ℕ))} {N τ q h τ' q' h' d lo : ℤ} {cost : ℤ → ℤ}
    (H : lineOk T N τ (tabRow T τ q h) (min (2 * h) (q - τ) + τ + 1).toNat τ' q' h' d lo cost = true)
    (hs : IsSt N τ' q' h') {ζ y : ℤ} (hz : Zr τ q h ζ)
    (hy : y = min (ζ + d) (min (2 * h') (q' - τ'))) (h1 : lo ≤ ζ) (h2 : -τ' ≤ y) :
    dg T τ q h ζ ≤ cost ζ + dg T τ' q' h' y := by
  obtain ⟨z1, z2, z3⟩ := hz
  have hb := (isStB_iff _ _ _ _).2 hs
  unfold lineOk at H
  rw [hb] at H
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at H
  have := H (ζ + τ).toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega), show ζ + τ - τ = ζ by ring, ← hy] at this
  rcases this with (h | h) | h
  · omega
  · omega
  · exact h

theorem tabOk_state {n : ℕ} {T : List (List (List ℕ))} (H : tabOk n T = true) {τ q h : ℤ}
    (hs : IsSt ((n : ℤ) - 1) τ q h) : stateOk T ((n : ℤ) - 1) τ q h = true ∧
      stateStart T ((n : ℤ) - 1) (iF ((n : ℤ) - 1) (aStar n)) τ q h = true := by
  have hb := (isStB_iff _ _ _ _).2 hs
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := hs
  unfold tabOk at H
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at H
  have := H.2 τ.toNat (by omega) q.toNat (by omega) h.toNat (by omega)
  rw [Int.toNat_of_nonneg a1, Int.toNat_of_nonneg a3, Int.toNat_of_nonneg a4, hb] at this
  simpa using this

theorem dg_mono {n : ℕ} {T : List (List (List ℕ))} (H : tabOk n T = true) {τ q h : ℤ}
    (hs : IsSt ((n : ℤ) - 1) τ q h) {ζ ζ' : ℤ} (hz : Zr τ q h ζ) (hz' : Zr τ q h ζ') (hl : ζ' ≤ ζ) :
    dg T τ q h ζ ≤ dg T τ q h ζ' := by
  have h1 := (tabOk_state H hs).1
  unfold stateOk at h1
  simp only [Bool.and_eq_true] at h1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h1
  obtain ⟨b1, b2, b3⟩ := hz'
  revert hz
  induction ζ, hl using Int.le_induction with
  | base => intro; exact le_rfl
  | succ y hy ih =>
    rintro ⟨c1, c2, c3⟩
    have h2 := lineOk_spec h1 hs (ζ := y + 1) (y := y) ⟨c1, c2, c3⟩ (by omega) (by omega) (by omega)
    have h3 := ih ⟨by omega, by omega, by omega⟩
    simp only [zero_add] at h2
    exact h2.trans h3

/-- A line of the check, at any `ζ' ≤ ζ + d` allowed after the event. -/
theorem line_dg {n : ℕ} {T : List (List (List ℕ))} (H : tabOk n T = true)
    {τ q h τ' q' h' d lo : ℤ} {cost : ℤ → ℤ}
    (L : lineOk T ((n : ℤ) - 1) τ (tabRow T τ q h) (min (2 * h) (q - τ) + τ + 1).toNat τ' q' h' d lo cost
      = true)
    (hs : IsSt ((n : ℤ) - 1) τ' q' h') {ζ ζ' : ℤ} (hz : Zr τ q h ζ) (hz' : Zr τ' q' h' ζ')
    (h1 : lo ≤ ζ) (h2 : ζ' ≤ ζ + d) : dg T τ q h ζ ≤ cost ζ + dg T τ' q' h' ζ' := by
  have hz'' := hz'
  obtain ⟨b1, b2, b3⟩ := hz'
  have h3 := lineOk_spec L hs hz rfl h1 (by omega)
  have h4 := dg_mono H hs (ζ := min (ζ + d) (min (2 * h') (q' - τ'))) (ζ' := ζ')
    ⟨by omega, by omega, by omega⟩ hz'' (by omega)
  linarith

theorem tabG_eq (T : List (List (List ℕ))) (τ q h ζ : ℤ) : tabG T τ q h ζ = dg T τ q h ζ := rfl

/-- Soundness of the table check: the function of a checked table is a `GoodPot`. -/
theorem up_tab_good (n : ℕ) (T : List (List (List ℕ))) (h : tabOk n T = true) :
    GoodPot ((n : ℤ) - 1) (tabG T) := by
  have hh := h
  unfold tabOk at hh
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, -⟩ := hh
  have S : ∀ {τ q h' : ℤ}, IsSt ((n : ℤ) - 1) τ q h' → _ := fun hs => (tabOk_state h hs).1
  unfold stateOk at S
  simp only [Bool.and_eq_true] at S
  have H := h
  refine { mono := ?_, A_half := ?_, A_full := ?_, C := ?_, D := ?_, E := ?_, F := ?_, B0 := ?_, frontC := ?_, frontA := ?_, frontDL := ?_, frontDR := ?_, q0 := ?_, RR := ?_, LR := ?_, three := ?_, RLRR := ?_ }
  · intro τ q h ζ ζ' s r r' hl
    rw [tabG_eq, tabG_eq]
    exact_mod_cast dg_mono H s r r' hl
  · intro τ q h ζ ζ' s r s' r' hl
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, L⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := S s
    have := line_dg H L s' r r' r.1 hl
    rw [tabG_eq, tabG_eq]
    exact_mod_cast (by linarith : dg T τ q h ζ ≤ dg T τ (q + 1) (h + 1) ζ')
  · intro τ q h z s h0 r s' r'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, L⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := S s
    have := line_dg H L s' r r' (by omega) le_rfl
    simp only [if_pos (show 2 * z % 2 = 0 by omega), show 2 * z / 2 = z by omega] at this
    rw [tabG_eq, tabG_eq]
    exact_mod_cast this
  · intro τ q h ζ ζ' s r s' r' hl
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, L⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := S s
    have := line_dg H L s' r r' r.1 hl
    rw [tabG_eq, tabG_eq]
    unfold Pot.c
    exact_mod_cast this
  · intro τ q h ζ ζ' s r s' r' hl
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, L1⟩, L2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := S s
    rw [tabG_eq, tabG_eq]
    unfold Pot.c
    rcases hl with hl | ⟨hl0, hl⟩
    · have := line_dg H L1 s' r r' r.1 (by omega)
      exact_mod_cast this
    · have := line_dg H L2 s' r r' hl0 hl
      exact_mod_cast this
  · intro τ q h ζ s r s' r'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, L⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := S s
    have := line_dg H L s' r r' r.1 (by omega)
    rw [tabG_eq, tabG_eq]
    exact_mod_cast (by linarith : dg T τ q h ζ ≤ dg T (τ + 2) q (h - 1) (ζ - 2))
  · intro τ q h ζ ζ' ht s r s' r' hl
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, L⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := S s
    rw [Bool.or_eq_true] at L
    have L' := L.resolve_left (by rcases ht with rfl | rfl <;> decide)
    have := line_dg H L' s' r r' r.1 (by omega)
    rw [tabG_eq, tabG_eq]
    exact_mod_cast this
  · intro q h ζ ζ' s r s' r' hl
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, L⟩, -⟩, -⟩, -⟩, -⟩ := S s
    rw [Bool.or_eq_true] at L
    have L' := L.resolve_left (by decide)
    have := line_dg H L' s' r r' r.1 (by omega)
    rw [tabG_eq, tabG_eq]
    exact_mod_cast this
  · intro τ q h ζ z s r h1 h2 h3 h4 s' r'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, L⟩, -⟩, -⟩, -⟩ := S s
    have := line_dg H L s' r r' h2 (by omega)
    have h5 : max 0 ((ζ + 1) / 2) ≤ z := by omega
    have h6 : dg T τ q h ζ ≤ 3 * z + (if τ = 3 then 3 else 0) + dg T (τ - 1) (q - 1) (h + 1) ζ := by
      linarith
    rw [tabG_eq, tabG_eq]
    exact_mod_cast h6
  · intro τ q h ζ ζ' ht s r s' r' hl
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, L⟩, -⟩, -⟩ := S s
    have := line_dg H L s' r r' r.1 (by omega)
    rw [tabG_eq, tabG_eq]
    exact_mod_cast this
  · intro τ q h ζ ζ' ht s r s' r' hl
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, L⟩, -⟩ := S s
    have := line_dg H L s' r r' r.1 hl
    rw [tabG_eq, tabG_eq]
    exact_mod_cast this
  · intro τ q h ζ ζ' s r s' r' hl
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, L⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := S s
    have := line_dg H L s' r r' r.1 (by omega)
    rw [tabG_eq, tabG_eq]
    unfold Pot.c
    exact_mod_cast this
  · intro τ h s
    obtain ⟨-, L⟩ := S s
    rw [Bool.or_eq_true] at L
    have L' := L.resolve_left (by decide)
    have := of_decide_eq_true L'
    rw [tabG_eq, dg, neg_add_cancel]
    exact_mod_cast this
  · have e : tabG T 3 1 ((n : ℤ) - 1 - 2) (-2) = (digit (tabRow T 3 1 ((n : ℤ) - 1 - 2)) 1 : ℚ) := rfl
    rw [e]; exact_mod_cast e1
  · unfold tabG; exact_mod_cast e2
  · have e : tabG T 2 1 ((n : ℤ) - 1 - 3) (-1) = (digit (tabRow T 2 1 ((n : ℤ) - 1 - 3)) 1 : ℚ) := rfl
    rw [e]; exact_mod_cast e3
  · have e : tabG T 3 2 ((n : ℤ) - 1 - 4) (-1) = (digit (tabRow T 3 2 ((n : ℤ) - 1 - 4)) 2 : ℚ) := rfl
    rw [e]; exact_mod_cast e4

end DijkstraThree.Up
