import FMS1.Defs.RunningTime
import EveryCaterpillar.Defs.Cover
import EveryCaterpillar.Support.Copy

namespace EveryCaterpillar

open SimpleGraph

/-- Spreading: if `φ` is a copy of `T` in `G_j`, then `φ u` is adjacent in `G_{j + r u}` to every
vertex outside the image of `φ`. -/
theorem spread_outside {V W : Type*} [Fintype V] {T : SimpleGraph W} {U : Finset W}
    {r : W → ℕ} (hU : IsRankedCover T U r) {G : SimpleGraph V}
    {j : ℕ} {φ : W → V} (hinj : Function.Injective φ)
    (hφ : ∀ a b, T.Adj a b → (FMS1.hProcess T G j).Adj (φ a) (φ b)) {w : V}
    (hw : w ∉ Set.range φ) :
    ∀ n, ∀ u ∈ U, r u = n → (FMS1.hProcess T G (j + n)).Adj (φ u) w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hu hn
    obtain ⟨x, hxU, hux, hx⟩ := hU.exit u hu
    have h1 := hU.one_le u hu
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [← Nat.add_assoc, hProcess_succ]
    refine hStep_adj_of_swap hinj
      (fun a b hab => hProcess_monotone T G (Nat.le_add_right j m) (hφ a b hab)) hux.symm
      (fun c hc => hw ⟨c, hc⟩) fun c hxc hcu => ?_
    have hc : c ∈ U := by
      rcases hU.cover hxc with h | h
      · exact absurd h hxU
      · exact h
    have hr := hx c hxc hcu
    exact hProcess_monotone T G (by omega : j + r c ≤ j + m) (ih (r c) (by omega) c hc rfl)

/-- Spreading from a copy along a ranked cover. Let `φ` be a copy of `T` in `G_j`, where `G_i` is the
`T`-process from `G`, and let `(U, r)` be a ranked cover of `T` with all ranks at most `ρ`.

* Every `φ u`, `u ∈ U`, is adjacent in `G_{j + r u}` to every vertex outside the image of `φ`.
* If the host has more vertices than `T`, then `φ` frames `U` in `G_{j + 2ρ}`: every `φ u`, `u ∈ U`,
  is adjacent there to every vertex outside `φ(U)`. -/
theorem lem_spread {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W) (U : Finset W)
    (r : W → ℕ) (hU : IsRankedCover T U r) (ρ : ℕ) (hρ : ∀ u ∈ U, r u ≤ ρ) (G : SimpleGraph V)
    (j : ℕ) (φ : W → V) (hinj : Function.Injective φ)
    (hφ : ∀ a b, T.Adj a b → (FMS1.hProcess T G j).Adj (φ a) (φ b)) :
    (∀ u ∈ U, ∀ w, w ∉ Set.range φ → (FMS1.hProcess T G (j + r u)).Adj (φ u) w) ∧
    (Fintype.card W < Fintype.card V → IsFrame T U φ (FMS1.hProcess T G (j + 2 * ρ))) := by
  classical
  refine ⟨fun u hu w hw => spread_outside hU hinj hφ hw _ u hu rfl, fun hn => ⟨hinj, ?_, ?_⟩⟩
  · intro a _ b _ hab
    exact hProcess_monotone T G (Nat.le_add_right j _) (hφ a b hab)
  · intro u hu w hw
    by_cases hr : w ∈ Set.range φ
    · obtain ⟨x, rfl⟩ := hr
      have hxU : x ∉ U := fun h => hw ⟨x, h, rfl⟩
      obtain ⟨w', hw'⟩ : ∃ w', w' ∉ Set.range φ := by
        by_contra hno
        push Not at hno
        exact absurd (Fintype.card_le_of_surjective φ hno) (not_le.2 hn)
      have key : ∀ c, T.Adj x c → (FMS1.hProcess T G (j + ρ)).Adj (φ c) w' := by
        intro c hc
        have hcU : c ∈ U := by
          rcases hU.cover hc with h | h
          · exact absurd h hxU
          · exact h
        exact hProcess_monotone T G (Nat.add_le_add_left (hρ c hcU) j)
          (spread_outside hU hinj hφ hw' _ c hcU rfl)
      have hinj' : Function.Injective (Function.update φ x w') := by
        intro c d hcd
        by_cases hc : c = x <;> by_cases hd : d = x
        · rw [hc, hd]
        · subst hc
          rw [Function.update_self, Function.update_of_ne hd] at hcd
          exact absurd ⟨d, hcd.symm⟩ hw'
        · subst hd
          rw [Function.update_self, Function.update_of_ne hc] at hcd
          exact absurd ⟨c, hcd⟩ hw'
        · rw [Function.update_of_ne hc, Function.update_of_ne hd] at hcd
          exact hinj hcd
      have hcopy : ∀ a b, T.Adj a b → (FMS1.hProcess T G (j + ρ)).Adj
          (Function.update φ x w' a) (Function.update φ x w' b) := by
        intro a b hab
        by_cases ha : a = x
        · subst ha
          rw [Function.update_self, Function.update_of_ne hab.ne']
          exact (key b hab).symm
        · by_cases hb : b = x
          · subst hb
            rw [Function.update_self, Function.update_of_ne ha]
            exact key a hab.symm
          · rw [Function.update_of_ne ha, Function.update_of_ne hb]
            exact hProcess_monotone T G (Nat.le_add_right j ρ) (hφ a b hab)
      have hout : φ x ∉ Set.range (Function.update φ x w') := by
        rintro ⟨c, hc⟩
        by_cases h : c = x
        · subst h
          rw [Function.update_self] at hc
          exact hw' ⟨c, hc.symm⟩
        · rw [Function.update_of_ne h] at hc
          exact h (hinj hc)
      have hfin := spread_outside hU hinj' hcopy hout _ u hu rfl
      rw [Function.update_of_ne (fun e => hxU (e ▸ hu) : u ≠ x)] at hfin
      have := hρ u hu
      exact hProcess_monotone T G (by omega : j + ρ + r u ≤ j + 2 * ρ) hfin
    · have := hρ u hu
      exact hProcess_monotone T G (by omega : j + r u ≤ j + 2 * ρ)
        (spread_outside hU hinj hφ hr _ u hu rfl)

end EveryCaterpillar
