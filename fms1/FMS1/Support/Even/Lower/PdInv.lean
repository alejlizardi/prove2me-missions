import FMS1.Support.Even.Lower.Round1
import FMS1.Support.Even.Lower.InvMono
import FMS1.Support.Even.Lower.StepEven
import FMS1.Support.Even.Lower.StepOdd
import FMS1.Support.Even.Lower.StepOddOne

/-!
# Support `evl.pd_inv`: every edge of `P^{Δ,i}` (`i ≥ 1`) satisfies `LInv k i`

Induction on `i`: base from `pd_round1`; step: old edges by `linv_mono`, new edges from a
`k`-vertex path (`HasKPath.exists_isPathFn`) by `linv_step_even` / `linv_step_odd` (`i ≥ 2`) /
`linv_step_odd_one` (`i = 1`). Replaces main.tex Lemmas 5.2, 5.3 and 5.4.
-/

namespace Cycbp

theorem pidx_tri {k ℓ : ℕ} (hk : 4 ≤ k) (hℓ : k - 1 ≤ ℓ) {x : Fin (ℓ + 3)}
    (h : x.val = 0 ∨ x.val = ℓ + 1 ∨ x.val = k - 2) : pidx ℓ x = 0 ∨ pidx ℓ x = k - 2 := by
  unfold pidx; split_ifs <;> omega

/-- Even edges of `P^{Δ,1}` lie in the triangle. -/
theorem pd_round1_tri {k ℓ : ℕ} (hk : 4 ≤ k) (heven : Even k) (hℓ : k - 1 ≤ ℓ)
    {x y : Fin (ℓ + 3)} (h : (proc k (PD ℓ) 1).Adj x y) (he : Even (pidx ℓ x + pidx ℓ y)) :
    (x.val = 0 ∨ x.val = ℓ + 1 ∨ x.val = k - 2) ∧ (y.val = 0 ∨ y.val = ℓ + 1 ∨ y.val = k - 2) := by
  obtain ⟨m, hm⟩ := heven
  rw [Nat.even_iff] at he
  rcases pd_round1 hk hℓ h with h1 | h1
  · exfalso; omega
  · exact h1

theorem linv_one_of {k a c : ℕ} (hk : 4 ≤ k) (heven : Even k)
    (h : (a + 1 = c ∨ c + 1 = a ∨ a + (k - 1) = c ∨ c + (k - 1) = a) ∨
      ((a = 0 ∨ a = k - 2) ∧ (c = 0 ∨ c = k - 2))) : LInv k 1 a c := by
  obtain ⟨m, hm⟩ := heven
  refine ⟨fun hn => ?_, fun he => ?_⟩
  · rw [Nat.even_iff] at hn
    rcases h with (h | h | h | h) | h
    · have e : (a : ℤ) - c = -1 := by omega
      rw [e]; exact ⟨⟨0, 1, by push_cast; ring⟩, ⟨1, 0, by push_cast; ring⟩⟩
    · have e : (a : ℤ) - c = 1 := by omega
      rw [e]; exact ⟨⟨1, 0, by push_cast; ring⟩, ⟨0, 1, by push_cast; ring⟩⟩
    · have e : (a : ℤ) - c = 1 - k := by omega
      rw [e]; exact ⟨⟨1, 1, by push_cast; ring⟩, ⟨0, 0, by push_cast; ring⟩⟩
    · have e : (a : ℤ) - c = k - 1 := by omega
      rw [e]; exact ⟨⟨0, 0, by push_cast; ring⟩, ⟨1, 1, by push_cast; ring⟩⟩
    · exfalso; omega
  · rw [Nat.even_iff] at he
    rcases h with (h | h | h | h) | ⟨ha, hc⟩
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · have hrep : ∀ u : ℕ, (u = 0 ∨ u = k - 2) → ∃ alp : ℤ, -1 ≤ alp ∧
          (u : ℤ) = (0 : ℕ) * ((k : ℤ) - 1) - alp * ((k : ℤ) - 2) - (0 : ℕ) * k := by
        intro u hu
        rcases hu with rfl | rfl
        · exact ⟨0, by norm_num, by simp⟩
        · refine ⟨-1, le_refl _, ?_⟩
          push_cast [show 2 ≤ k by omega]; ring
      obtain ⟨alp, ha1, ha2⟩ := hrep a ha
      obtain ⟨gam, hg1, hg2⟩ := hrep c hc
      exact ⟨0, 0, 0, 0, alp, gam, ha1, hg1, by simp, ha2, hg2⟩

theorem pd_linv_one {k ℓ : ℕ} (hk : 4 ≤ k) (heven : Even k) (hℓ : k - 1 ≤ ℓ)
    {x y : Fin (ℓ + 3)} (h : (proc k (PD ℓ) 1).Adj x y) :
    LInv k 1 (pidx ℓ x) (pidx ℓ y) := by
  apply linv_one_of hk heven
  rcases pd_round1 hk hℓ h with h1 | ⟨hx, hy⟩
  · exact Or.inl h1
  · exact Or.inr ⟨pidx_tri hk hℓ hx, pidx_tri hk hℓ hy⟩

theorem pd_linv {k ℓ i : ℕ} (hk : 4 ≤ k) (heven : Even k) (hℓ : k - 1 ≤ ℓ) (hi : 1 ≤ i)
    {x y : Fin (ℓ + 3)} (h : (proc k (PD ℓ) i).Adj x y) :
    LInv k i (pidx ℓ x) (pidx ℓ y) := by
  induction i, hi using Nat.le_induction generalizing x y with
  | base => exact pd_linv_one hk heven hℓ h
  | succ i hi ih =>
    rw [proc_succ] at h
    rcases h with h | ⟨_, hp⟩
    · exact linv_mono hk (ih h)
    · obtain ⟨f, hf⟩ := hp.exists_isPathFn
      have hj : ∀ t, t + 1 < k → LInv k i (pidx ℓ (f t)) (pidx ℓ (f (t + 1))) :=
        fun t ht => ih (hf.adj t ht)
      have h0 : pidx ℓ (f 0) = pidx ℓ x := by rw [hf.start]
      have h1 : pidx ℓ (f (k - 1)) = pidx ℓ y := by rw [hf.stop]
      by_cases he : Even (pidx ℓ x + pidx ℓ y)
      · have := linv_step_even hk heven hi (fun t => pidx ℓ (f t)) hj (by simpa [h0, h1] using he)
        simpa [h0, h1] using this
      · rcases Nat.lt_or_ge 1 i with h2 | h2
        · have := linv_step_odd hk heven h2 (fun t => pidx ℓ (f t)) hj
            (by simpa [h0, h1] using he)
          simpa [h0, h1] using this
        · obtain rfl : i = 1 := by omega
          exact linv_step_odd_one hk heven hℓ hf (fun u v huv => ih huv)
            (fun u v huv hev => pd_round1_tri hk heven hℓ huv hev) he

end Cycbp
