import Definitions.Def_KMeansLine_Step

namespace KMeansLine

theorem lem_step {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (x : Fin n → ℝ) (hx : StrictMono x)
    (b : State n k) (hb : b.AllNonempty) :
    (∀ j, 0 < j → j < k → b.centre x j < b.centre x (j + 1)) ∧
    (∀ b' : State n k, IsStep x b b' →
      b'.cutAt 0 = 0 ∧ b'.cutAt k = n ∧
      (∀ j, 0 < j → j < k →
        b'.cutAt j =
          (Finset.univ.filter
            (fun p : Fin n => 2 * x p ≤ b.centre x j + b.centre x (j + 1))).card) ∧
      (∀ j, 0 < j → j < k → ∀ r : Fin n,
        r.val + 1 ≤ b'.cutAt j ↔ 2 * x r ≤ b.centre x j + b.centre x (j + 1))) ∧
    (∀ b' : State n k,
      (∀ j, 0 < j → j < k →
        b'.cutAt j =
          (Finset.univ.filter
            (fun p : Fin n => 2 * x p ≤ b.centre x j + b.centre x (j + 1))).card) →
      IsStep x b b') ∧
    ∃ b' : State n k, IsStep x b b' := by sorry

end KMeansLine
