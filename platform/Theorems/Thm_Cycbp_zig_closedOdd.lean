import Definitions.Def_Cycbp_PathFn

namespace Cycbp

universe u

theorem zig_closedOdd {V : Type u} {G : SimpleGraph V} {k m : ℕ} (hk : 4 ≤ k)
    (hcl : ∀ x y, x ≠ y → HasKPath G k x y → G.Adj x y) {f : ℕ → V} {x y : V}
    (hf : IsPathFn G (m + 1) f x y) :
    ∀ (j n a : ℕ) (g : ℕ → V), IsPathFn G n g (f 0) (f a) →
      (∀ i, i < n → ∃ l, l ≤ a + 1 ∧ g i = f l) → a + j * (k - 2) + 1 ≤ m →
      ∃ g' : ℕ → V, IsPathFn G (n + 2 * j) g' (f 0) (f (a + j * (k - 2))) ∧
        ∀ i, i < n + 2 * j → ∃ l, l ≤ a + j * (k - 2) + 1 ∧ g' i = f l := by sorry

end Cycbp
