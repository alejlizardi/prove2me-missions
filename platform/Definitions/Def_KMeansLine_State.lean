import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fintype.Basic

namespace KMeansLine

/-- A state: a sequence of cuts `0 = b_0 ≤ b_1 ≤ ... ≤ b_k = n`. Clusters may be empty. -/
@[ext]
structure State (n k : ℕ) where
  /-- The cuts `b_0, ..., b_k`. -/
  cut : Fin (k + 1) → ℕ
  /-- `b_0 = 0`. -/
  cut_zero : cut 0 = 0
  /-- `b_k = n`. -/
  cut_last : cut (Fin.last k) = n
  /-- `b_0 ≤ b_1 ≤ ... ≤ b_k`. -/
  mono : Monotone cut

namespace State

variable {n k : ℕ}

/-- The cut `b_j` for a natural index `j ≤ k`; for `j > k` (not used by the source) it is `n`. -/
def cutAt (b : State n k) (j : ℕ) : ℕ :=
  if h : j < k + 1 then b.cut ⟨j, h⟩ else n

/-- Cluster `j`, for `1 ≤ j ≤ k` (1-based): the points `x_r` with `b_{j-1} < r ≤ b_j`,
where the index `p : Fin n` stands for the source's `r = p.val + 1`. -/
def cluster (b : State n k) (j : ℕ) : Finset (Fin n) :=
  {p | b.cutAt (j - 1) < p.val + 1 ∧ p.val + 1 ≤ b.cutAt j}

/-- All clusters are non-empty: `b_0 < b_1 < ... < b_k`. -/
def AllNonempty (b : State n k) : Prop :=
  ∀ j, j < k → b.cutAt j < b.cutAt (j + 1)

end State

end KMeansLine
