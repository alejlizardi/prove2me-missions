import Definitions.Def_FMS1_Even_Upper_NonBip_MidPath

namespace Cycbp

universe u

namespace MidPathAux

variable {V : Type u} {G : SimpleGraph V}

theorem path_of_arms {k b : ℕ} (hk : 3 ≤ k) (hb : k - 1 = b) {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) (hcL : c < L) (hL : L ≤ 2 * c + 1) (hne : u 0 ≠ u L)
    (A B : ℕ → ℕ) (n n' : ℕ) (hn : 0 < n) (hn' : 0 < n')
    (hA0 : A 0 = 0) (hAn : A (n - 1) = c) (hB0 : B 0 = 0) (hBn : B (n' - 1) = L - 1 - c)
    (hAle : ∀ i, i < n → A i ≤ c) (hBle : ∀ j, j < n' → B j ≤ L - 1 - c)
    (hAst : ∀ i, i + 1 < n → A (i + 1) = A i + 1 ∨ A i = A (i + 1) + 1 ∨
      A (i + 1) = A i + b ∨ A i = A (i + 1) + b)
    (hBst : ∀ j, j + 1 < n' → B (j + 1) = B j + 1 ∨ B j = B (j + 1) + 1 ∨
      B (j + 1) = B j + b ∨ B j = B (j + 1) + b)
    (hAinj : ∀ i j, i < n → j < n → A i = A j → i = j)
    (hBinj : ∀ i j, i < n' → j < n' → B i = B j → i = j)
    (hAB : ∀ i j, i < n → j < n' → A i = B j → A i = 0 ∨ A i = c) :
    IsPathFn (proc k G 1) (n + n') (fun i => u (armPos n c A B i)) (u 0) (u L) := by sorry

end MidPathAux

end Cycbp
