/-
# The chord theorem for even `k`, part 0: three step claims under weaker size hypotheses

The published proof of the odd chord theorem (`FMS1/Cycbp/Chord{E,P,K}.lean`) states its step claims
with the size hypotheses that occur for odd `k`. For even `k` the same certificates are needed in
three boundary situations (CT-EVEN, FINDINGS R1.4, "What is taken from the odd proof"):

* Step P when `2j = k` (there `2j + 1 ≤ k`): `Wk.P1`, …, `Wk.stepP`;
* (E1)-(E3) when `|Y_i| = 1` (there `|Y_i| ≥ 2`): `Wk.E1`, `Wk.E2`, `Wk.E3`;
* (K3) when `|Y_g| = 1` (there `|Y_g| ≥ 2`): `Wk.K3`.

The proofs below are the published ones, verbatim, with the one hypothesis weakened in each section
(generated from the published files; the certificates do not change).

Status: 0 `sorry`, 0 `axiom`.
-/
import FMS1.Cycbp.ChordK

namespace Cycbp

namespace Wk

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {k : ℕ}

/-! ## Step P with `2j ≤ k` -/

section StepP

variable (hk5 : 5 ≤ k) {j i : ℕ} (hi : 1 ≤ i) (hX : 2 * i + 2 ≤ j) (hjh : 2 * j ≤ k)
  (H : HoldsBip k j i (by omega))

include hk5 hi hX hjh H


/-- (P1), `α z_0`: `X, ↑[N, 2N-2], ↓[N-2, 1], N-1, 2N-1, Y, 0`. -/
theorem P1_zero :
    (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) + 1)) (cv (by omega) (-(i : ℤ))) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(i : ℤ) + 1, true, j - 2 * i - 1⟩
    [⟨(j : ℤ) - i, true, 2 * i⟩, ⟨(i : ℤ) - 1, false, 2 * i - 1⟩, ⟨(i : ℤ), true, 1⟩,
      ⟨(j : ℤ) + i, true, k - j - 2 * i⟩, ⟨-(i : ℤ), true, 1⟩]
    (-(i : ℤ)) ((i : ℤ) + 1) (-(i : ℤ)) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- (P1), `α z_q`, `2 ≤ q ≤ N-3` (`y = q - i`): `X, ↑[N, 2N-1], Y, ↑[0, q-1], ↓[N-1, q]`. -/
theorem P1_low {y : ℤ} (h0 : 2 - (i : ℤ) ≤ y) (h1 : y ≤ (i : ℤ) - 2) (hp : (y + i) % 2 = 0) :
    (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) + 1)) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(i : ℤ) + 1, true, j - 2 * i - 1⟩
    [⟨(j : ℤ) - i, true, k - j⟩, ⟨-(i : ℤ), true, (y + i).toNat⟩,
      ⟨(i : ℤ), false, (2 * i + 1 - (y + i)).toNat⟩]
    (-(i : ℤ)) ((i : ℤ) + 1) y (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- (P1), `α z_{N+1}`: `X, N, 0, Y⁻, ↓[2N-1, N+2], ↓[N-1, 1], N+1`. -/
theorem P1_N1 :
    (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) + 1)) (cv (by omega) ((j : ℤ) - i + 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(i : ℤ) + 1, true, j - 2 * i - 1⟩
    [⟨(j : ℤ) - i, true, 1⟩, ⟨-(i : ℤ), true, 1⟩, ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩,
      ⟨(j : ℤ) + i, false, 2 * i - 1⟩, ⟨(i : ℤ), false, 2 * i⟩, ⟨(j : ℤ) - i + 1, true, 1⟩]
    (-(i : ℤ)) ((i : ℤ) + 1) ((j : ℤ) - i + 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- (P1), `α z_q`, `N+3 ≤ q ≤ 2N-2` (`y = q + j - 3i - 1`): `X, ↑[N, q-1], ↓[N-1, 0], Y⁻, ↓[2N-1, q]`. -/
theorem P1_high {y : ℤ} (h0 : (j : ℤ) - i + 3 ≤ y) (h1 : y ≤ (j : ℤ) + i - 1)
    (hp : (y + i + j + 1) % 2 = 0) :
    (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) + 1)) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(i : ℤ) + 1, true, j - 2 * i - 1⟩
    [⟨(j : ℤ) - i, true, (y - (j - i)).toNat⟩, ⟨(i : ℤ), false, 2 * i + 1⟩,
      ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩, ⟨(j : ℤ) + i, false, ((j : ℤ) + i - y + 1).toNat⟩]
    (-(i : ℤ)) ((i : ℤ) + 1) y (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- **(P1)**: `α z` for every `z ∈ W_i` of the other colour than `α`. -/
theorem P1 {y : ℤ} (hz : ZE j i y) :
    (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) + 1)) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  unfold ZE at hz
  rcases (by omega : y = -(i : ℤ) ∨ (2 - (i : ℤ) ≤ y ∧ y ≤ (i : ℤ) - 2 ∧ (y + i) % 2 = 0) ∨
      y = (i : ℤ) ∨ y = (j : ℤ) - i + 1 ∨
      ((j : ℤ) - i + 3 ≤ y ∧ y ≤ (j : ℤ) + i - 1 ∧ (y + i + j + 1) % 2 = 0)) with h | h | h | h | h
  · rw [h]; exact P1_zero hk5 hi hX hjh H
  · exact P1_low hk5 hi hX hjh H h.1 h.2.1 h.2.2
  · rw [h]; exact JJ_cyc' hk2 j (i + 1) (Or.inr (Or.inl (by ring)))
  · rw [h]; exact P1_N1 hk5 hi hX hjh H
  · exact P1_high hk5 hi hX hjh H h.1 h.2.1 h.2.2

/-- (P2), `δ z_q`, `2 ≤ q ≤ N-3`: `Y⁻, ↓[2N-1, N], X⁻, ↓[N-1, q+1], ↑[0, q]`. -/
theorem P2_low {y : ℤ} (h0 : 2 - (i : ℤ) ≤ y) (h1 : y ≤ (i : ℤ) - 2) (hp : (y + i) % 2 = 0) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, ((k : ℤ) - 1 - (y + i)).toNat⟩
    [⟨-(i : ℤ), true, (y + i + 1).toNat⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) y (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- (P2), `δ z_{N-1}`: `Y⁻, ↓[2N-1, N+1], ↑[1, N-2], 0, N, X⁻, N-1`. -/
theorem P2_N1 :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) (i : ℤ)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 1⟩
    [⟨1 - (i : ℤ), true, 2 * i - 1⟩, ⟨-(i : ℤ), true, 1⟩, ⟨(j : ℤ) - i, false, j - 2 * i + 1⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) (i : ℤ) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- (P2), `δ z_q`, `N+1 ≤ q ≤ 2N-4`: `Y⁻, ↓[2N-1, q+1], ↑[0, N-1], X, ↑[N, q]`. -/
theorem P2_high {y : ℤ} (h0 : (j : ℤ) - i + 1 ≤ y) (h1 : y ≤ (j : ℤ) + i - 3)
    (hp : (y + i + j + 1) % 2 = 0) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, ((k : ℤ) - i - 1 - y).toNat⟩
    [⟨-(i : ℤ), true, (y + i + 1).toNat⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) y (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- (P2), `δ z_{2N-2}`: `Y⁻, 2N-1, N-1, X, ↑[N, 2N-3], ↑[0, N-2], 2N-2`. -/
theorem P2_top :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) ((j : ℤ) + i - 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 2 * i⟩
    [⟨(i : ℤ), true, j - 1⟩, ⟨-(i : ℤ), true, 2 * i⟩, ⟨(j : ℤ) + i - 1, true, 1⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) ((j : ℤ) + i - 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- **(P2)**: `δ z` for every `z ∈ W_i` of the other colour than `δ` (the colour of `α`). -/
theorem P2 {y : ℤ} (hz : ZE j i y) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  unfold ZE at hz
  rcases (by omega : y = -(i : ℤ) ∨ (2 - (i : ℤ) ≤ y ∧ y ≤ (i : ℤ) - 2 ∧ (y + i) % 2 = 0) ∨
      y = (i : ℤ) ∨ ((j : ℤ) - i + 1 ≤ y ∧ y ≤ (j : ℤ) + i - 3 ∧ (y + i + j + 1) % 2 = 0) ∨
      y = (j : ℤ) + i - 1) with h | h | h | h | h
  · rw [h]; exact JJ_cyc' hk2 j (i + 1) (Or.inl (by ring))
  · exact P2_low hk5 hi hX hjh H h.1 h.2.1 h.2.2
  · rw [h]; exact P2_N1 hk5 hi hX hjh H
  · exact P2_high hk5 hi hX hjh H h.1 h.2.1 h.2.2
  · rw [h]; exact P2_top hk5 hi hX hjh H

/-- **(P3)**, `α γ`: `X, ↑[N, 2N-1], ↓[N-1, 0], Y⁻`. -/
theorem P3 :
    (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) + 1)) (cv (by omega) ((j : ℤ) + i + 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(i : ℤ) + 1, true, j⟩
    [⟨(i : ℤ), false, 2 * i + 1⟩, ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩]
    (-(i : ℤ)) ((i : ℤ) + 1) ((j : ℤ) + i + 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

omit hi in
/-- **(P4)**, `i ≥ 2`, `z_{N-2} z_{N+1}`: `↓[N-2, 0], Y⁻, ↓[2N-1, N+2], N-1, X, N, N+1`. -/
theorem P4a (hi2 : 2 ≤ i) :
    (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) - 1)) (cv (by omega) ((j : ℤ) - i + 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(i : ℤ) - 1, false, 2 * i⟩
    [⟨(k : ℤ) - i - 1, false, k - j - 2⟩, ⟨(i : ℤ), true, j - 2 * i + 2⟩]
    (-(i : ℤ)) ((i : ℤ) - 1) ((j : ℤ) - i + 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

omit hi in
/-- **(P4)**, `i ≥ 2`, `z_{2N-2} z_1`: `↑[1, N-1], X, ↑[N, 2N-3], 0, Y⁻, 2N-1, 2N-2`. -/
theorem P4b (hi2 : 2 ≤ i) :
    (JJ k j (i + 1)).Adj (cv (by omega) (1 - (i : ℤ))) (cv (by omega) ((j : ℤ) + i - 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨1 - (i : ℤ), true, j + 2 * i - 2⟩
    [⟨-(i : ℤ), true, 1⟩, ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩, ⟨(j : ℤ) + i, false, 2⟩]
    (-(i : ℤ)) (1 - (i : ℤ)) ((j : ℤ) + i - 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- (P1) by σ: `β z_q`, `q` odd. -/
theorem P1' {y : ℤ} (hz : ZE j i ((j : ℤ) - y)) :
    (JJ k j (i + 1)).Adj (cv (by omega) ((j : ℤ) - i - 1)) (cv (by omega) y) :=
  JJ_sig' (by omega) (by omega) (i + 1) (P1 hk5 hi hX hjh H hz) (by ring) (by ring)

/-- (P2) by σ: `γ z_q`, `q` odd. -/
theorem P2' {y : ℤ} (hz : ZE j i ((j : ℤ) - y)) :
    (JJ k j (i + 1)).Adj (cv (by omega) ((j : ℤ) + i + 1)) (cv (by omega) y) :=
  JJ_sig' (by omega) (by omega) (i + 1) (P2 hk5 hi hX hjh H hz) (by ring) (by ring)

/-- (P3) by σ: `β δ`. -/
theorem P3' :
    (JJ k j (i + 1)).Adj (cv (by omega) ((j : ℤ) - i - 1)) (cv (by omega) (-(i : ℤ) - 1)) :=
  JJ_sig' (by omega) (by omega) (i + 1) (P3 hk5 hi hX hjh H) (by ring) (by ring)

/-- Pairs inside `W_i` that are bichromatic and not gap pairs of level `i`: in `Bip(i)`, or a gap
pair of level `i - 1` ((P4), or the chord when `i = 1`). -/
theorem P_inner {x y : ℤ} (hx : Wm j i x) (hy : Wm j i y) (hb : BicP j x y) (hg : ¬ Gap j i x y) :
    (JJ k j (i + 1)).Adj (cv (by omega) x) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  by_cases hg' : Gap j ((i : ℤ) - 1) x y
  · unfold Gap at hg'
    rcases (by omega : i = 1 ∨ 2 ≤ i) with hi1 | hi2
    · -- the chord
      exact JJ_mono (adjBip hk2 (by omega) (by omega) H (by omega))
    · rcases hg' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · convert P4a hk5 hX hjh H hi2 using 3 <;> ring
      · convert (P4a hk5 hX hjh H hi2).symm using 3 <;> ring
      · convert P4b hk5 hX hjh H hi2 using 3 <;> ring
      · convert (P4b hk5 hX hjh H hi2).symm using 3 <;> ring
  · exact JJ_mono (H x y ⟨hx, hy, hb, hg, hg'⟩)

/-- **Step P, `|X_i| ≥ 2`:** `Bip(i+1)`. -/
theorem stepP (hX3 : 2 * i + 3 ≤ j) : HoldsBip k j (i + 1) (by omega) := by
  have hk2 : 2 ≤ k := by omega
  have hW : ∀ z : ℤ, Wm j (i + 1) z → z = -(i : ℤ) - 1 ∨ z = (i : ℤ) + 1 ∨ z = (j : ℤ) - i - 1 ∨
      z = (j : ℤ) + i + 1 ∨ Wm j i z := by
    intro z hz; unfold Wm at hz ⊢; push_cast at hz; omega
  intro x y hB
  obtain ⟨hWx, hWy, hb, hg1, hg0⟩ := hB
  have e : ((i + 1 : ℕ) : ℤ) - 1 = i := by push_cast; ring
  rw [e] at hg0
  have e' : ((i + 1 : ℕ) : ℤ) = i + 1 := by push_cast; ring
  rw [e'] at hg1
  rcases hW x hWx with hx | hx | hx | hx | hx <;> rcases hW y hWy with hy | hy | hy | hy | hy
  -- x = δ
  · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
  · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
  · rw [hx, hy]; exact (P3' hk5 hi hX hjh H).symm
  · exfalso; rw [hx, hy] at hg1; unfold Gap at hg1; omega
  · rw [hx]; rw [hx] at hb; unfold Wm at hy; unfold BicP at hb
    exact P2 hk5 hi hX hjh H (by unfold ZE; omega)
  -- x = α
  · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
  · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
  · exfalso; rw [hx, hy] at hg1; unfold Gap at hg1; omega
  · rw [hx, hy]; exact P3 hk5 hi hX hjh H
  · rw [hx]; rw [hx] at hb; unfold Wm at hy; unfold BicP at hb
    exact P1 hk5 hi hX hjh H (by unfold ZE; omega)
  -- x = β
  · rw [hx, hy]; exact P3' hk5 hi hX hjh H
  · exfalso; rw [hx, hy] at hg1; unfold Gap at hg1; omega
  · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
  · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
  · rw [hx]; rw [hx] at hb; unfold Wm at hy; unfold BicP at hb
    exact P1' hk5 hi hX hjh H (by unfold ZE; omega)
  -- x = γ
  · exfalso; rw [hx, hy] at hg1; unfold Gap at hg1; omega
  · rw [hx, hy]; exact (P3 hk5 hi hX hjh H).symm
  · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
  · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
  · rw [hx]; rw [hx] at hb; unfold Wm at hy; unfold BicP at hb
    exact P2' hk5 hi hX hjh H (by unfold ZE; omega)
  -- x ∈ W_i
  · rw [hy]; rw [hy] at hb; unfold Wm at hx; unfold BicP at hb
    exact (P2 hk5 hi hX hjh H (by unfold ZE; omega)).symm
  · rw [hy]; rw [hy] at hb; unfold Wm at hx; unfold BicP at hb
    exact (P1 hk5 hi hX hjh H (by unfold ZE; omega)).symm
  · rw [hy]; rw [hy] at hb; unfold Wm at hx; unfold BicP at hb
    exact (P1' hk5 hi hX hjh H (by unfold ZE; omega)).symm
  · rw [hy]; rw [hy] at hb; unfold Wm at hx; unfold BicP at hb
    exact (P2' hk5 hi hX hjh H (by unfold ZE; omega)).symm
  · exact P_inner hk5 hi hX hjh H hx hy hb hg0

end StepP

/-- The chain of Bip's with `2j ≤ k`. -/
theorem Bip_chain (hk5 : 5 ≤ k) {j : ℕ} (hj4 : 4 ≤ j) (hjh : 2 * j ≤ k) :
    ∀ t, 2 * (1 + t) + 1 ≤ j → HoldsBip k j (1 + t) (by omega) := by
  intro t
  induction t with
  | zero => intro _; exact Bip_one hk5 hj4 (by omega)
  | succ t ih =>
    intro ht
    exact stepP hk5 (i := 1 + t) (by omega) (by omega) hjh (ih (by omega)) (by omega)

/-! ## (E1)-(E3) with `|Y_i| ≥ 1` -/

section StepE

variable (hk5 : 5 ≤ k) {j i : ℕ} (hj2 : 2 ≤ j) (hje : j % 2 = 0) (hi : 1 ≤ i)
  (hY : j + 2 * i + 2 ≤ k) (H : HoldsCl k j i (by omega))

include hk5 hj2 hje hi hY H

/-- (E1), `L' y_q` for `2 ≤ q ≤ N-4`: `Y⁻, ↓[N-1, q+1], 1, 0, ↑[2, q]`. -/
theorem E1_mid {q : ℕ} (hq2 : 2 ≤ q) (hqN : q + 4 ≤ j + 2 * i + 1) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) ((q : ℤ) - i)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩
    [⟨(j : ℤ) + i, false, j + 2 * i - q⟩, ⟨1 - (i : ℤ), false, 2⟩, ⟨2 - (i : ℤ), true, q - 1⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) ((q : ℤ) - i) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_ (by blk_tac) (by blk_tac)
  jumps <;> exact adjCl hk2 (by omega) (by omega) H (by unfold Cl; omega)

/-- (E1), `L' y_1`: `Y⁻, N-1, N-2, ↑[2, N-3], 0, 1`. -/
theorem E1_one :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) (1 - (i : ℤ))) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩
    [⟨(j : ℤ) + i, false, 2⟩, ⟨2 - (i : ℤ), true, j + 2 * i - 3⟩, ⟨-(i : ℤ), true, 2⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) (1 - (i : ℤ)) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjCl hk2 (by omega) (by omega) H (by unfold Cl; omega)

/-- (E1), `L' y_{N-3}`, `N ≥ 7`: `Y⁻, N-1, N-2, ↑[2, N-4], 0, 1, N-3`. -/
theorem E1_N3 (hN : 7 ≤ j + 2 * i + 1) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) ((j : ℤ) + i - 2)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩
    [⟨(j : ℤ) + i, false, 2⟩, ⟨2 - (i : ℤ), true, j + 2 * i - 4⟩, ⟨-(i : ℤ), true, 2⟩,
      ⟨(j : ℤ) + i - 2, true, 1⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) ((j : ℤ) + i - 2) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjCl hk2 (by omega) (by omega) H (by unfold Cl; omega)

/-- (E1), `L' y_{N-3}`, `N = 5`: `Y⁻, 4, 3, 1, 0, 2` (the jump `y_3 y_1` is the chord). -/
theorem E1_N3_five (hN : j + 2 * i + 1 = 5) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) ((j : ℤ) + i - 2)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩
    [⟨(j : ℤ) + i, false, 2⟩, ⟨1 - (i : ℤ), false, 2⟩, ⟨2 - (i : ℤ), true, 1⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) ((j : ℤ) + i - 2) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjCl hk2 (by omega) (by omega) H (by unfold Cl; omega)

/-- (E1), `L' y_{N-2}`: `Y⁻, N-1, 2, 0, 1, ↑[3, N-2]`. -/
theorem E1_N2 :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) ((j : ℤ) + i - 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩
    [⟨(j : ℤ) + i, true, 1⟩, ⟨2 - (i : ℤ), true, 1⟩, ⟨-(i : ℤ), true, 2⟩,
      ⟨3 - (i : ℤ), true, j + 2 * i - 3⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) ((j : ℤ) + i - 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjCl hk2 (by omega) (by omega) H (by unfold Cl; omega)

/-- **(E1)**, `L' y_q` for `1 ≤ q ≤ N-2`. -/
theorem E1 {q : ℕ} (hq1 : 1 ≤ q) (hqN : q + 2 ≤ j + 2 * i + 1) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) ((q : ℤ) - i)) := by
  rcases (by omega : q = 1 ∨ (2 ≤ q ∧ q + 4 ≤ j + 2 * i + 1) ∨ q + 3 = j + 2 * i + 1 ∨
      q + 2 = j + 2 * i + 1) with h | h | h | h
  · have := E1_one hk5 hj2 hje hi hY H
    rwa [show (1 : ℤ) - i = (q : ℤ) - i by omega] at this
  · exact E1_mid hk5 hj2 hje hi hY H h.1 h.2
  · rcases (by omega : 7 ≤ j + 2 * i + 1 ∨ j + 2 * i + 1 = 5) with h' | h'
    · have := E1_N3 hk5 hj2 hje hi hY H h'
      rwa [show (j : ℤ) + i - 2 = (q : ℤ) - i by omega] at this
    · have := E1_N3_five hk5 hj2 hje hi hY H h'
      rwa [show (j : ℤ) + i - 2 = (q : ℤ) - i by omega] at this
  · have := E1_N2 hk5 hj2 hje hi hY H
    rwa [show (j : ℤ) + i - 1 = (q : ℤ) - i by omega] at this

/-- **(E2)**, `y_1 y_{N-1}`: `1, ↑[3, N-2], 2, 0, Y⁻, N-1`. -/
theorem E2 :
    (JJ k j (i + 1)).Adj (cv (by omega) (1 - (i : ℤ))) (cv (by omega) ((j : ℤ) + i)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨1 - (i : ℤ), true, 1⟩
    [⟨3 - (i : ℤ), true, j + 2 * i - 3⟩, ⟨2 - (i : ℤ), true, 1⟩, ⟨-(i : ℤ), true, 1⟩,
      ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩, ⟨(j : ℤ) + i, true, 1⟩]
    (-(i : ℤ)) (1 - (i : ℤ)) ((j : ℤ) + i) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjCl hk2 (by omega) (by omega) H (by unfold Cl; omega)

/-- **(E3)**, `y_1 y_{N-2}`: `↑[1, N-3], 0, Y⁻, N-1, N-2`. -/
theorem E3 :
    (JJ k j (i + 1)).Adj (cv (by omega) (1 - (i : ℤ))) (cv (by omega) ((j : ℤ) + i - 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨1 - (i : ℤ), true, j + 2 * i - 2⟩
    [⟨-(i : ℤ), true, 1⟩, ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩, ⟨(j : ℤ) + i, false, 2⟩]
    (-(i : ℤ)) (1 - (i : ℤ)) ((j : ℤ) + i - 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjCl hk2 (by omega) (by omega) H (by unfold Cl; omega)

end StepE

/-! ## (K3) with `|Y_g| ≥ 1` -/

section StepK

variable (hk5 : 5 ≤ k) {j g : ℕ} (hg2 : 2 ≤ g) (hj : j = 2 * g) (hjh : 2 * j + 1 ≤ k)
  (H : HoldsHub k j g (by omega))

include hk5 hg2 hj hjh H

section K3

variable (hY : 2 * j + 2 ≤ k)
include hY

theorem K3a :
    (JJ k j (g + 1)).Adj (cv (by omega) (-(g : ℤ) - 1)) (cv (by omega) ((j : ℤ) + g - 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨(k : ℤ) - g - 1, false, k - 4 * g⟩
    [⟨(g : ℤ), true, j - 1⟩, ⟨-(g : ℤ), true, 2 * g⟩, ⟨(j : ℤ) + g - 1, true, 1⟩]
    (-(g : ℤ)) (-(g : ℤ) - 1) ((j : ℤ) + g - 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

theorem K3b {w : ℤ} (h0 : (g : ℤ) + 2 ≤ w) (h1 : w ≤ (j : ℤ) + g - 2) (pw : (w - g) % 2 = 0) :
    (JJ k j (g + 1)).Adj (cv (by omega) (-(g : ℤ) - 1)) (cv (by omega) w) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨(k : ℤ) - g - 1, false, ((k : ℤ) - g - 1 - w).toNat⟩
    [⟨(g : ℤ) - 1, false, 2 * g⟩, ⟨(g : ℤ), true, (w - g + 1).toNat⟩]
    (-(g : ℤ)) (-(g : ℤ) - 1) w (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

theorem K3c {w : ℤ} (h0 : (g : ℤ) + 1 ≤ w) (h1 : w ≤ (j : ℤ) + g - 3) (pw : (w - g) % 2 = 1) :
    (JJ k j (g + 1)).Adj (cv (by omega) (-(g : ℤ) - 1)) (cv (by omega) w) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨(k : ℤ) - g - 1, false, ((k : ℤ) - g - 1 - w).toNat⟩
    [⟨-(g : ℤ), true, (w + g + 1).toNat⟩]
    (-(g : ℤ)) (-(g : ℤ) - 1) w (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

theorem K3d {w : ℤ} (h0 : 2 - (g : ℤ) ≤ w) (h1 : w ≤ (g : ℤ) - 2) (pw : (w + g) % 2 = 0) :
    (JJ k j (g + 1)).Adj (cv (by omega) (-(g : ℤ) - 1)) (cv (by omega) w) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨(k : ℤ) - g - 1, false, k - 2 * g - 1⟩
    [⟨(g : ℤ), false, ((g : ℤ) - w).toNat⟩, ⟨-(g : ℤ), true, (w + g + 1).toNat⟩]
    (-(g : ℤ)) (-(g : ℤ) - 1) w (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

theorem K3e {w : ℤ} (h0 : 1 - (g : ℤ) ≤ w) (h1 : w ≤ (g : ℤ) - 1) (pw : (w + g) % 2 = 1) :
    (JJ k j (g + 1)).Adj (cv (by omega) (-(g : ℤ) - 1)) (cv (by omega) w) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨(k : ℤ) - g - 1, false, k - 2 * g - 1⟩
    [⟨(g : ℤ), true, 1⟩, ⟨-(g : ℤ), true, (w + g).toNat⟩, ⟨(g : ℤ) - 1, false, ((g : ℤ) - w).toNat⟩]
    (-(g : ℤ)) (-(g : ℤ) - 1) w (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

theorem K3f :
    (JJ k j (g + 1)).Adj (cv (by omega) (-(g : ℤ) - 1)) (cv (by omega) (g : ℤ)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨(k : ℤ) - g - 1, false, k - 2 * g - 1⟩
    [⟨(g : ℤ) - 3, false, 2 * g - 2⟩, ⟨(g : ℤ) - 1, false, 2⟩, ⟨(g : ℤ), true, 1⟩]
    (-(g : ℤ)) (-(g : ℤ) - 1) (g : ℤ) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

/-- **(K3)**: `δ' v` for every `v ∈ [-g, j+g-1]`. -/
theorem K3 {v : ℤ} (h0 : -(g : ℤ) ≤ v) (h1 : v ≤ (j : ℤ) + g - 1) :
    (JJ k j (g + 1)).Adj (cv (by omega) (-(g : ℤ) - 1)) (cv (by omega) v) := by
  have hk2 : 2 ≤ k := by omega
  rcases (by omega : v = -(g : ℤ) ∨ v = (g : ℤ) ∨ v = (j : ℤ) + g - 1 ∨
      ((g : ℤ) + 2 ≤ v ∧ v ≤ (j : ℤ) + g - 2 ∧ (v - g) % 2 = 0) ∨
      ((g : ℤ) + 1 ≤ v ∧ v ≤ (j : ℤ) + g - 3 ∧ (v - g) % 2 = 1) ∨
      (2 - (g : ℤ) ≤ v ∧ v ≤ (g : ℤ) - 2 ∧ (v + g) % 2 = 0) ∨
      (1 - (g : ℤ) ≤ v ∧ v ≤ (g : ℤ) - 1 ∧ (v + g) % 2 = 1)) with h | h | h | h | h | h | h
  · exact JJ_cyc' hk2 j (g + 1) (Or.inl (by omega))
  · rw [h]; exact K3f hk5 hg2 hj hjh H hY
  · rw [h]; exact K3a hk5 hg2 hj hjh H hY
  · exact K3b hk5 hg2 hj hjh H hY h.1 h.2.1 h.2.2
  · exact K3c hk5 hg2 hj hjh H hY h.1 h.2.1 h.2.2
  · exact K3d hk5 hg2 hj hjh H hY h.1 h.2.1 h.2.2
  · exact K3e hk5 hg2 hj hjh H hY h.1 h.2.1 h.2.2

end K3

end StepK

end Wk

end Cycbp
