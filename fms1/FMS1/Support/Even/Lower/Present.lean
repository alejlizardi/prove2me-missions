import FMS1.Support.Even.Lower.PD
import FMS1.Support.Even.Lower.ClosedOdd

/-!
# Support `evl.present`: `v_ℓ w_ℓ` is an edge of the final graph of `P^Δ` (`ℓ ≥ k²`)

The final graph `F = proc k (PD ℓ) (runTime k (PD ℓ))` is closed (`proc_runTime_stable`) and
contains `P^Δ` (`proc_mono`). By `closed_path_adj_odd`: `v_ℓ ~ u` with `u = v_0` (ℓ odd; path
`v_ℓ … v_0`) or `u = w_0` (ℓ even; path `v_ℓ … v_1 v_0 w_0`); then the odd path
`w_ℓ v_{ℓ−1} … v_1 w_0 v_ℓ` (ℓ even) or `w_ℓ v_{ℓ−1} … v_1 w_0 v_0 v_ℓ` (ℓ odd) in `F` gives
`v_ℓ ~ w_ℓ`. Replaces the paper's appeal to Theorem 4.2(iii).
-/

namespace Cycbp

/-- The vertex with value `min a (ℓ+2)`. -/
def pdMk (ℓ a : ℕ) : Fin (ℓ + 3) := ⟨min a (ℓ + 2), by omega⟩

/-- `pidx` on raw values. -/
def pdPi (ℓ a : ℕ) : ℕ := if a ≤ ℓ then a else if a ≤ ℓ + 1 then 0 else ℓ

theorem pdMk_eq_iff {ℓ a b : ℕ} : pdMk ℓ a = pdMk ℓ b ↔ min a (ℓ + 2) = min b (ℓ + 2) := by
  constructor
  · intro h; exact congrArg Fin.val h
  · intro h; exact Fin.ext h

theorem pidx_pdMk {ℓ a : ℕ} (ha : a ≤ ℓ + 2) : pidx ℓ (pdMk ℓ a) = pdPi ℓ a := by
  unfold pidx pdPi pdMk
  simp only
  split_ifs <;> omega

theorem pd_adj_mk {ℓ a b : ℕ} (ha : a ≤ ℓ + 2) (hb : b ≤ ℓ + 2) (hne : a ≠ b)
    (h : pdPi ℓ a + 1 = pdPi ℓ b ∨ pdPi ℓ b + 1 = pdPi ℓ a ∨ (pdPi ℓ a = 0 ∧ pdPi ℓ b = 0)) :
    (PD ℓ).Adj (pdMk ℓ a) (pdMk ℓ b) := by
  refine ⟨?_, ?_⟩
  · intro e
    rw [pdMk_eq_iff] at e
    omega
  · rw [pidx_pdMk ha, pidx_pdMk hb]
    exact h

/-- First path: `v_ℓ, v_{ℓ-1}, …, v_0, w_0`. -/
def gA (ℓ t : ℕ) : ℕ := if t ≤ ℓ then ℓ - t else ℓ + 1

/-- Second path, `ℓ` even: `w_ℓ, v_{ℓ-1}, …, v_1, w_0, v_ℓ`. -/
def gBe (ℓ t : ℕ) : ℕ := if t = 0 then ℓ + 2 else if t < ℓ then ℓ - t else if t = ℓ then ℓ + 1 else ℓ

/-- Second path, `ℓ` odd: `w_ℓ, v_{ℓ-1}, …, v_1, w_0, v_0, v_ℓ`. -/
def gBo (ℓ t : ℕ) : ℕ :=
  if t = 0 then ℓ + 2 else if t < ℓ then ℓ - t else if t = ℓ then ℓ + 1 else if t = ℓ + 1 then 0
  else ℓ

theorem pdV_eq (ℓ : ℕ) : pdV ℓ = pdMk ℓ ℓ := Fin.ext (by simp [pdV, pdMk])

theorem pdW_eq (ℓ : ℕ) : pdW ℓ = pdMk ℓ (ℓ + 2) := Fin.ext (by simp [pdW, pdMk])

theorem gA_cases (ℓ t : ℕ) (ht : t < ℓ + 2) :
    (t ≤ ℓ ∧ gA ℓ t = ℓ - t) ∨ (t = ℓ + 1 ∧ gA ℓ t = ℓ + 1) := by
  unfold gA
  by_cases h : t ≤ ℓ
  · exact Or.inl ⟨h, if_pos h⟩
  · exact Or.inr ⟨by omega, if_neg h⟩

theorem gBe_cases (ℓ t : ℕ) (ht : t < ℓ + 2) :
    (t = 0 ∧ gBe ℓ t = ℓ + 2) ∨ ((0 < t ∧ t < ℓ) ∧ gBe ℓ t = ℓ - t) ∨
      (t = ℓ ∧ gBe ℓ t = ℓ + 1) ∨ (t = ℓ + 1 ∧ gBe ℓ t = ℓ) := by
  unfold gBe
  by_cases h0 : t = 0
  · exact Or.inl ⟨h0, if_pos h0⟩
  rw [if_neg h0]
  by_cases h1 : t < ℓ
  · exact Or.inr (Or.inl ⟨⟨by omega, h1⟩, if_pos h1⟩)
  rw [if_neg h1]
  by_cases h2 : t = ℓ
  · exact Or.inr (Or.inr (Or.inl ⟨h2, if_pos h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, if_neg h2⟩))

theorem gBo_cases (ℓ t : ℕ) (ht : t < ℓ + 3) :
    (t = 0 ∧ gBo ℓ t = ℓ + 2) ∨ ((0 < t ∧ t < ℓ) ∧ gBo ℓ t = ℓ - t) ∨
      (t = ℓ ∧ gBo ℓ t = ℓ + 1) ∨ (t = ℓ + 1 ∧ gBo ℓ t = 0) ∨ (t = ℓ + 2 ∧ gBo ℓ t = ℓ) := by
  unfold gBo
  by_cases h0 : t = 0
  · exact Or.inl ⟨h0, if_pos h0⟩
  rw [if_neg h0]
  by_cases h1 : t < ℓ
  · exact Or.inr (Or.inl ⟨⟨by omega, h1⟩, if_pos h1⟩)
  rw [if_neg h1]
  by_cases h2 : t = ℓ
  · exact Or.inr (Or.inr (Or.inl ⟨h2, if_pos h2⟩))
  rw [if_neg h2]
  by_cases h3 : t = ℓ + 1
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, if_pos h3⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, if_neg h3⟩)))

theorem pd_final_adj {k ℓ : ℕ} (hk : 4 ≤ k) (heven : Even k) (hℓ : k ^ 2 ≤ ℓ) :
    (proc k (PD ℓ) (runTime k (PD ℓ))).Adj (pdV ℓ) (pdW ℓ) := by
  set F := proc k (PD ℓ) (runTime k (PD ℓ)) with hF
  have hcl : ∀ x y, x ≠ y → HasKPath F k x y → F.Adj x y := by
    intro x y hne hp
    have hs := proc_runTime_stable k (PD ℓ)
    rw [proc_succ] at hs
    rw [hF, hs]
    exact Or.inr ⟨hne, hp⟩
  have hle : PD ℓ ≤ F := proc_mono k (PD ℓ) (Nat.zero_le _)
  have hk2 : 16 ≤ k ^ 2 := by nlinarith
  have hℓ2 : 16 ≤ ℓ := by omega
  rcases Nat.even_or_odd ℓ with hev | hod
  · -- ℓ even
    have hA : IsPathFn F (ℓ + 1 + 1) (fun t => pdMk ℓ (gA ℓ t)) (pdMk ℓ ℓ) (pdMk ℓ (ℓ + 1)) := {
      pos := by omega
      start := by
        rw [pdMk_eq_iff]
        rcases gA_cases ℓ 0 (by omega) with ⟨c, e⟩ | ⟨c, e⟩ <;> rw [e] <;> omega
      stop := by
        rw [pdMk_eq_iff]
        rcases gA_cases ℓ (ℓ + 1 + 1 - 1) (by omega) with ⟨c, e⟩ | ⟨c, e⟩ <;> rw [e] <;> omega
      adj := fun i hi => by
        show F.Adj (pdMk ℓ (gA ℓ i)) (pdMk ℓ (gA ℓ (i + 1)))
        rcases gA_cases ℓ i (by omega) with ⟨c, e⟩ | ⟨c, e⟩ <;>
        rcases gA_cases ℓ (i + 1) (by omega) with ⟨c', e'⟩ | ⟨c', e'⟩ <;> rw [e, e'] <;>
        first
          | omega
          | exact hle (pd_adj_mk (by omega) (by omega) (by omega) (by unfold pdPi; split_ifs <;> omega))
      inj := fun i j hi hj e0 => by
        have e1 := (pdMk_eq_iff).1 e0
        rcases gA_cases ℓ i (by omega) with ⟨c, e⟩ | ⟨c, e⟩ <;>
        rcases gA_cases ℓ j (by omega) with ⟨c', e'⟩ | ⟨c', e'⟩ <;> rw [e, e'] at e1 <;> omega }
    have h1 : F.Adj (pdMk ℓ ℓ) (pdMk ℓ (ℓ + 1)) :=
      closed_path_adj_odd hk heven hcl hA (by rw [Nat.odd_add_one, Nat.not_odd_iff_even]; exact hev)
        (by omega)
    have hB : IsPathFn F (ℓ + 1 + 1) (fun t => pdMk ℓ (gBe ℓ t)) (pdMk ℓ (ℓ + 2)) (pdMk ℓ ℓ) := {
      pos := by omega
      start := by
        rw [pdMk_eq_iff]
        rcases gBe_cases ℓ 0 (by omega) with ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ <;> rw [e] <;> omega
      stop := by
        rw [pdMk_eq_iff]
        rcases gBe_cases ℓ (ℓ + 1 + 1 - 1) (by omega) with ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ <;>
          rw [e] <;> omega
      adj := fun i hi => by
        show F.Adj (pdMk ℓ (gBe ℓ i)) (pdMk ℓ (gBe ℓ (i + 1)))
        rcases gBe_cases ℓ i (by omega) with ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ <;>
        rcases gBe_cases ℓ (i + 1) (by omega) with ⟨c', e'⟩ | ⟨c', e'⟩ | ⟨c', e'⟩ | ⟨c', e'⟩ <;>
        rw [e, e'] <;>
        first
          | omega
          | exact h1.symm
          | exact hle (pd_adj_mk (by omega) (by omega) (by omega) (by unfold pdPi; split_ifs <;> omega))
      inj := fun i j hi hj e0 => by
        have e1 := (pdMk_eq_iff).1 e0
        rcases gBe_cases ℓ i (by omega) with ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ <;>
        rcases gBe_cases ℓ j (by omega) with ⟨c', e'⟩ | ⟨c', e'⟩ | ⟨c', e'⟩ | ⟨c', e'⟩ <;>
        rw [e, e'] at e1 <;> omega }
    have h2 := closed_path_adj_odd hk heven hcl hB
      (by rw [Nat.odd_add_one, Nat.not_odd_iff_even]; exact hev) (by omega)
    rw [pdV_eq, pdW_eq]
    exact h2.symm
  · -- ℓ odd
    have hA : IsPathFn F (ℓ + 1) (fun t => pdMk ℓ (gA ℓ t)) (pdMk ℓ ℓ) (pdMk ℓ 0) := {
      pos := by omega
      start := by
        rw [pdMk_eq_iff]
        rcases gA_cases ℓ 0 (by omega) with ⟨c, e⟩ | ⟨c, e⟩ <;> rw [e] <;> omega
      stop := by
        rw [pdMk_eq_iff]
        rcases gA_cases ℓ (ℓ + 1 - 1) (by omega) with ⟨c, e⟩ | ⟨c, e⟩ <;> rw [e] <;> omega
      adj := fun i hi => by
        show F.Adj (pdMk ℓ (gA ℓ i)) (pdMk ℓ (gA ℓ (i + 1)))
        rcases gA_cases ℓ i (by omega) with ⟨c, e⟩ | ⟨c, e⟩ <;>
        rcases gA_cases ℓ (i + 1) (by omega) with ⟨c', e'⟩ | ⟨c', e'⟩ <;> rw [e, e'] <;>
        first
          | omega
          | exact hle (pd_adj_mk (by omega) (by omega) (by omega) (by unfold pdPi; split_ifs <;> omega))
      inj := fun i j hi hj e0 => by
        have e1 := (pdMk_eq_iff).1 e0
        rcases gA_cases ℓ i (by omega) with ⟨c, e⟩ | ⟨c, e⟩ <;>
        rcases gA_cases ℓ j (by omega) with ⟨c', e'⟩ | ⟨c', e'⟩ <;> rw [e, e'] at e1 <;> omega }
    have h1 : F.Adj (pdMk ℓ ℓ) (pdMk ℓ 0) := closed_path_adj_odd hk heven hcl hA hod (by omega)
    have hB : IsPathFn F (ℓ + 2 + 1) (fun t => pdMk ℓ (gBo ℓ t)) (pdMk ℓ (ℓ + 2)) (pdMk ℓ ℓ) := {
      pos := by omega
      start := by
        rw [pdMk_eq_iff]
        rcases gBo_cases ℓ 0 (by omega) with ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ <;>
          rw [e] <;> omega
      stop := by
        rw [pdMk_eq_iff]
        rcases gBo_cases ℓ (ℓ + 2 + 1 - 1) (by omega) with ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ |
          ⟨c, e⟩ <;> rw [e] <;> omega
      adj := fun i hi => by
        show F.Adj (pdMk ℓ (gBo ℓ i)) (pdMk ℓ (gBo ℓ (i + 1)))
        rcases gBo_cases ℓ i (by omega) with ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ <;>
        rcases gBo_cases ℓ (i + 1) (by omega) with ⟨c', e'⟩ | ⟨c', e'⟩ | ⟨c', e'⟩ | ⟨c', e'⟩ |
          ⟨c', e'⟩ <;>
        rw [e, e'] <;>
        first
          | omega
          | exact h1.symm
          | exact hle (pd_adj_mk (by omega) (by omega) (by omega) (by unfold pdPi; split_ifs <;> omega))
      inj := fun i j hi hj e0 => by
        have e1 := (pdMk_eq_iff).1 e0
        rcases gBo_cases ℓ i (by omega) with ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ <;>
        rcases gBo_cases ℓ j (by omega) with ⟨c', e'⟩ | ⟨c', e'⟩ | ⟨c', e'⟩ | ⟨c', e'⟩ | ⟨c', e'⟩ <;>
        rw [e, e'] at e1 <;> omega }
    have h2 := closed_path_adj_odd hk heven hcl hB
      (by obtain ⟨c, hc⟩ := hod; exact ⟨c + 1, by omega⟩) (by omega)
    rw [pdV_eq, pdW_eq]
    exact h2.symm

end Cycbp
