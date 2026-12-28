import DijkstraThree.Upper.WordTools

namespace DijkstraThree.Up

/-- How first letter, rest and `LR` behave under concatenation. -/
theorem up_append (u t : List Sym) :
    (1 ≤ letters u → fst (u ++ t) = fst u ∧ rest (u ++ t) = rest u ++ t) ∧
    (letters u = 0 → fst (u ++ t) = fst t ∧ rest (u ++ t) = rest t) ∧
    lr (u ++ t) = lr u + lr t + (u.count .L : ℤ) * t.count .R :=
  ⟨fst_rest_in u t, fst_rest_front u t, lr_append u t⟩

end DijkstraThree.Up
