import Mathlib
import FMS1.Cycbp.Basic
import FMS1.Cycbp.PathFn
import FMS1.Cycbp.PathRound
import FMS1.Cycbp.LemmaC

/-!
# Support `sup.k3_lower`: the path `P_n` needs `⌈log₂(n − 1)⌉` rounds in the `K_3`-process

On `pathGraph n`, by induction `G_t` only contains pairs `ij` with `|i − j| ≤ 2^t` (a new edge
closes a path `x z y` with both steps `≤ 2^t`). So if `2^t < n − 1` the pair `{0, n − 1}` is
absent from `G_t`; since `P_n` is connected, the stable graph is complete, so `G_t` is not stable.
Hence `τ_{K_3}(P_n) ≥ ⌈log₂(n − 1)⌉` (main.tex l.148).
-/

namespace Cycbp

open SimpleGraph

/-- Edges of `G_i` on the path join vertices at distance `≤ 2^i`. -/
theorem k3_path_adj_le (n : ℕ) : ∀ (i : ℕ) (x y : Fin n), (proc 3 (pathGraph n) i).Adj x y →
    x.val ≤ y.val + 2 ^ i ∧ y.val ≤ x.val + 2 ^ i := by
  intro i
  induction i with
  | zero =>
    intro x y h
    rw [proc_zero, pathGraph_adj] at h
    simp only [pow_zero]
    omega
  | succ i ih =>
    intro x y h
    rw [proc_succ] at h
    rcases h with h | ⟨-, hp⟩
    · have := ih x y h
      have : 2 ^ i ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · obtain ⟨f, hf⟩ := hp.exists_isPathFn
      have h1 := ih (f 0) (f 1) (hf.adj 0 (by omega))
      have h2 := ih (f 1) (f 2) (hf.adj 1 (by omega))
      have hs : f 0 = x := hf.start
      have ht : f 2 = y := hf.stop
      rw [hs] at h1
      rw [ht] at h2
      rw [pow_succ]
      omega

/-- All pairs at distance `≤ 2^i` are edges of `G_i`. -/
theorem k3_path_adj_of_le (n : ℕ) : ∀ (i : ℕ) (x y : Fin n), x ≠ y →
    x.val ≤ y.val + 2 ^ i → y.val ≤ x.val + 2 ^ i → (proc 3 (pathGraph n) i).Adj x y := by
  intro i
  induction i with
  | zero =>
    intro x y hne h1 h2
    have : x.val ≠ y.val := fun e => hne (Fin.ext e)
    rw [proc_zero, pathGraph_adj]
    simp only [pow_zero] at h1 h2
    omega
  | succ i ih =>
    have key : ∀ x y : Fin n, x.val < y.val → y.val ≤ x.val + 2 ^ (i + 1) →
        (proc 3 (pathGraph n) (i + 1)).Adj x y := by
      intro x y hlt hle
      rw [proc_succ]
      by_cases hd : y.val ≤ x.val + 2 ^ i
      · exact Or.inl (ih x y (fun e => by rw [e] at hlt; omega) (by omega) hd)
      · right
        refine ⟨fun e => by rw [e] at hlt; omega, ?_⟩
        have hpos : 0 < 2 ^ i := by positivity
        rw [pow_succ] at hle
        have hz : x.val + 2 ^ i < n := by omega
        let z : Fin n := ⟨x.val + 2 ^ i, hz⟩
        have hxz := ih x z (fun e => by
          have := congrArg Fin.val e; simp only [z] at this; omega)
          (by simp only [z]; omega) (by simp only [z]; omega)
        have hzy := ih z y (fun e => by
          have := congrArg Fin.val e; simp only [z] at this; omega)
          (by simp only [z]; omega) (by simp only [z]; omega)
        let g : ℕ → ℕ := fun t => if t = 0 then x.val else if t = 1 then x.val + 2 ^ i else y.val
        refine hasKPath_of_vals g (by norm_num) (fun t ht => by
            simp only [g]; split_ifs <;> omega) ?_ ?_ x y (by simp [g]) (by simp [g])
        · intro t ht
          rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
          · simpa [g] using hxz
          · simpa [g] using hzy
        · intro t₁ t₂ h₁ h₂ e
          simp only [g] at e
          split_ifs at e <;> omega
    intro x y hne h1 h2
    have : x.val ≠ y.val := fun e => hne (Fin.ext e)
    rcases lt_or_gt_of_ne this with h | h
    · exact key x y h h2
    · exact (key y x h h1).symm

theorem clog_le_runTime_three_pathGraph (n : ℕ) :
    Nat.clog 2 (n - 1) ≤ runTime 3 (pathGraph n) := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  by_contra hlt
  push Not at hlt
  set τ := runTime 3 (pathGraph n)
  have hp : 0 < 2 ^ τ := by positivity
  have hpn : 0 < 2 ^ n := by positivity
  have hn : 0 < n := by omega
  let a : Fin n := ⟨0, hn⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hT : ¬ (proc 3 (pathGraph n) τ).Adj a b := by
    intro h
    have := k3_path_adj_le n τ a b h
    simp [a, b] at this
    omega
  have hbig : n - 1 < 2 ^ n := by
    have := Nat.lt_two_pow_self (n := n)
    omega
  have ht : (proc 3 (pathGraph n) n).Adj a b :=
    k3_path_adj_of_le n n a b (fun e => by
      have := congrArg Fin.val e; simp [a, b] at this; omega)
      (by simp [a, b]) (by simp [a, b]; omega)
  have := lt_runTime_of_adj hT ht
  omega

end Cycbp
