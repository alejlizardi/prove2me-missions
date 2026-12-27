import Definitions.Def_KMeansLine_Mean

namespace KMeansLine

/-- The data and properties of Lemma 1 (barrier) for the points `x`, the number of clusters `k`,
the cut `i`, the level `p` (1-based) and the real `z`. The lemma's hypotheses `0 < i < k`,
`1 ≤ p ≤ n` and `z > x_p` are not separate fields. All three follow from the fields; for the last,
apply `mean_lt` at `j = i`, `a = p - 1`, `c = p`, using `q_i = p < q_{i+1}`.
The values of `q` outside `A..B` and of `mu` outside
`A+1..B` are irrelevant. The source's integers `q_j` are all `≥ 0` by (b) and monotonicity,
so they are natural numbers here. -/
structure Barrier {n : ℕ} (x : Fin n → ℝ) (k i p : ℕ) (z : ℝ) where
  /-- The left end index. -/
  A : ℕ
  /-- The right end index. -/
  B : ℕ
  /-- The levels `q_A < ... < q_B`. -/
  q : ℕ → ℕ
  /-- The reals `mu_{A+1}, ..., mu_B`. -/
  mu : ℕ → ℝ
  /-- `A < i`. -/
  A_lt : A < i
  /-- `i < B`. -/
  lt_B : i < B
  /-- `B ≤ k`. -/
  B_le : B ≤ k
  /-- `q_A < q_{A+1} < ... < q_B`. -/
  q_lt : ∀ j, A ≤ j → j < B → q j < q (j + 1)
  /-- `q_i = p`. -/
  q_i : q i = p
  /-- `1 ≤ q_j ≤ n` for `A < j < B`. -/
  q_mem : ∀ j, A < j → j < B → 1 ≤ q j ∧ q j ≤ n
  /-- `mu_{i+1} = z`. -/
  mu_i : mu (i + 1) = z
  /-- (a) `mu_j + mu_{j+1} = 2 x_{q_j}` for `A < j < B`; the point `x_{q_j}` is `x r` for the
  `r : Fin n` with `r.val + 1 = q_j`, which exists by `q_mem`. -/
  mu_add : ∀ j, A < j → j < B → ∀ r : Fin n, r.val + 1 = q j → mu j + mu (j + 1) = 2 * x r
  /-- (b), left end: `q_A = 0`, or `A = 0` and `q_0 ≥ 1`. -/
  left_end : q A = 0 ∨ (A = 0 ∧ 1 ≤ q 0)
  /-- (b), right end: `q_B = n + 1`, or `B = k` and `q_k ≤ n`. -/
  right_end : q B = n + 1 ∨ (B = k ∧ q k ≤ n)
  /-- (c), first half, for the source's index `j + 1`, `A < j + 1 ≤ B`: if `0 ≤ a < c ≤ n`,
  `a ≥ q_j` and `c ≥ q_{j+1}`, then `m(a,c) > mu_{j+1}`. -/
  lt_mean : ∀ j, A ≤ j → j < B → ∀ a c, a < c → c ≤ n →
    q j ≤ a → q (j + 1) ≤ c → mu (j + 1) < mean x a c
  /-- (c), second half, for the source's index `j + 1`, `A < j + 1 ≤ B`: if `0 ≤ a < c ≤ n`,
  `a < q_j` and `c < q_{j+1}`, then `m(a,c) < mu_{j+1}`. -/
  mean_lt : ∀ j, A ≤ j → j < B → ∀ a c, a < c → c ≤ n →
    a < q j → c < q (j + 1) → mean x a c < mu (j + 1)

end KMeansLine
