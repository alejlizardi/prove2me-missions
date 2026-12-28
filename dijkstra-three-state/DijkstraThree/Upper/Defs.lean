import DijkstraThree.Word.Basic
import DijkstraThree.Pot.Defs
import DijkstraThree.Defs.Exact
import DijkstraThree.Upper.Tables

/-!
# The potential on words (PROOF.md, Sections 3, 6, 7)

A word with at least one letter is `holes ++ x :: v`: `x` is its first letter (`fst`), `v` what follows
(`rest`, with its holes). `N` is the length of the word. As in `Pot`, half-integers are doubled:
`ζ2 = 2ζ`, `A = 2a`. Potentials are rational numbers.
-/

namespace DijkstraThree.Up

/-- The first letter of a word (`O` if there is none). -/
def fst : List Sym → Sym
  | [] => .O
  | .O :: v => fst v
  | .L :: _ => .L
  | .R :: _ => .R

/-- What follows the first letter (`[]` if there is none). -/
def rest : List Sym → List Sym
  | [] => []
  | .O :: v => rest v
  | .L :: v => v
  | .R :: v => v

/-- The letters of a word in order, without the holes. -/
def lets (w : List Sym) : List Sym := w.filter fun a => decide (a ≠ .O)

/-- `p`: the number of `L` after the first letter. -/
def nL (w : List Sym) : ℤ := (rest w).count .L

/-- `q`: the number of `R` after the first letter. -/
def nR (w : List Sym) : ℤ := (rest w).count .R

/-- `h`: the number of holes of the whole word. -/
def nO (w : List Sym) : ℤ := w.count .O

/-- `LR(v)`: the number of pairs (an `L` of `v`, a later `R` of `v`). -/
def lr : List Sym → ℤ
  | [] => 0
  | .L :: v => v.count .R + lr v
  | .O :: v => lr v
  | .R :: v => lr v

/-- The table of `τ` by first letter and `s ∈ {0,1,2}`. -/
def tau (x : Sym) (s : ℤ) : ℤ :=
  match x with
  | .L => if s = 0 then 0 else if s = 1 then 2 else 1
  | .R => if s = 0 then 1 else if s = 1 then 3 else 2
  | .O => 0

/-- `τ` of a word. -/
def tauW (w : List Sym) : ℤ := tau (fst w) (sMod w)

/-- A nonempty mark of `v`: an `R` of `v` which is the `i`-th from the left and has gap `z`. -/
def IsMark (v : List Sym) (i z : ℤ) : Prop :=
  ∃ v1 v2 : List Sym, v = v1 ++ .R :: v2 ∧ i = v1.count .R + 1 ∧ z = v2.count .O

/-- `ζ2 = 2ζ` for some mark of the word: `-τ` for the empty mark, `min(2z, i - τ)` for `(i,z)`. -/
def IsZeta (w : List Sym) (ζ2 : ℤ) : Prop :=
  ζ2 = -tauW w ∨ ∃ i z : ℤ, IsMark (rest w) i z ∧ ζ2 = min (2 * z) (i - tauW w)

/-- The marks `(i, z)` of `v` as a list, when `k` letters `R` stand before `v`. -/
def marks : ℤ → List Sym → List (ℤ × ℤ)
  | _, [] => []
  | k, .R :: v => (k + 1, (v.count .O : ℤ)) :: marks (k + 1) v
  | k, .L :: v => marks k v
  | k, .O :: v => marks k v

/-- All values `ζ2` of a word, as a list. -/
def zetas (w : List Sym) : List ℤ :=
  -tauW w :: (marks 0 (rest w)).map fun m => min (2 * m.2) (m.1 - tauW w)

/-- `g = 10N/3 - 2p - 4q`. -/
def gRef (N p q : ℤ) : ℚ := 10 * (N : ℚ) / 3 - 2 * p - 4 * q

/-- `θ_s = 0, 1, 1/2` for `s = 0, 1, 2`. -/
def theta (s : ℤ) : ℚ := if s = 0 then 0 else if s = 1 then 1 else 1 / 2

/-- The last summand of `W`: `2N + g/2 + l_s` for first letter `L`, `r_s` for `R`. -/
def front (x : Sym) (s N p q : ℤ) : ℚ :=
  match x with
  | .L => 2 * (N : ℚ) + gRef N p q / 2 + (if s = 0 then -8 / 3 else if s = 1 then -4 / 3 else -1)
  | .R => if s = 0 then 0 else if s = 1 then 1 / 3 else -1 / 3
  | .O => 0

/-- The reference function `W`. -/
def Wref (x : Sym) (s N p q : ℤ) : ℚ :=
  (N : ℚ) * (10 * p + 11 * q) / 3 - (p : ℚ) ^ 2 - 4 * p * q - 5 / 2 * (q : ℚ) ^ 2 - 7 / 3 * p - q / 6
    - theta s * gRef N p q + front x s N p q

/-- `2 LR(v) + W` of a word. -/
def ref (w : List Sym) : ℚ :=
  2 * (lr (rest w) : ℚ) + Wref (fst w) (sMod w) w.length (nL w) (nR w)

/-- The cost of an event of weight `W0` from `w` to `w'`. -/
def cost (w w' : List Sym) (W0 : ℤ) : ℚ := ref w - ref w' - W0

/-- The minimum of `G(τ,q,h,ζ2)` over all marks of the word. -/
def FMin (G : ℤ → ℤ → ℤ → ℤ → ℚ) (w : List Sym) : ℚ :=
  ((zetas w).map (G (tauW w) (nR w) (nO w))).foldr min (G (tauW w) (nR w) (nO w) (-tauW w))

/-- `Φ = 2 LR(v) + W - (N+11)/3 - min over marks of G`; the source has `G = F`. -/
def Phi (G : ℤ → ℤ → ℤ → ℤ → ℚ) (w : List Sym) : ℚ := ref w - ((w.length : ℚ) + 11) / 3 - FMin G w

/-- `Ψ = Φ - Pos`. -/
def Psi (G : ℤ → ℤ → ℤ → ℤ → ℚ) (w : List Sym) : ℚ := Phi G w - wPos w

/-- `(τ,q,h)` belongs to a word of length `N` with at least two letters: with `p = N-1-q-h`, `τ` fixes
`p - q` mod 3. -/
def IsSt (N τ q h : ℤ) : Prop :=
  0 ≤ τ ∧ τ ≤ 3 ∧ 0 ≤ q ∧ 0 ≤ h ∧ q + h ≤ N - 1 ∧ h ≤ N - 2 ∧
    (N - 1 - 2 * q - h) % 3 = (if τ = 1 then 1 else if τ = 2 then 0 else 2)

/-- The range of `ζ2` over the marks at `(τ,q,h)`. -/
def Zr (τ q h ζ2 : ℤ) : Prop := -τ ≤ ζ2 ∧ ζ2 ≤ 2 * h ∧ ζ2 ≤ q - τ

/-- What the argument on words needs of a function `G(τ,q,h,ζ2)`: it is non-increasing in `ζ2`;
`G(before) ≤ cost + G(after)` in every line of Lemma 3; upper bounds for the short words of Section 6,
each at one mark. The arguments with a prime belong to the word after the event. -/
structure GoodPot (N : ℤ) (G : ℤ → ℤ → ℤ → ℤ → ℚ) : Prop where
  mono : ∀ τ q h ζ ζ' : ℤ, IsSt N τ q h → Zr τ q h ζ → Zr τ q h ζ' → ζ' ≤ ζ → G τ q h ζ ≤ G τ q h ζ'
  A_half : ∀ τ q h ζ ζ' : ℤ, IsSt N τ q h → Zr τ q h ζ → IsSt N τ (q + 1) (h + 1) →
    Zr τ (q + 1) (h + 1) ζ' → ζ' ≤ ζ + 1 → G τ q h ζ ≤ G τ (q + 1) (h + 1) ζ'
  A_full : ∀ τ q h z : ℤ, IsSt N τ q h → 0 ≤ z → Zr τ q h (2 * z) → IsSt N τ (q + 1) (h + 1) →
    Zr τ (q + 1) (h + 1) (2 * z + 2) →
    G τ q h (2 * z) ≤ 3 * ((h : ℚ) - z) + G τ (q + 1) (h + 1) (2 * z + 2)
  C : ∀ τ q h ζ ζ' : ℤ, IsSt N τ q h → Zr τ q h ζ → IsSt N τ (q - 2) (h + 1) →
    Zr τ (q - 2) (h + 1) ζ' → ζ' ≤ ζ + 2 → G τ q h ζ ≤ Pot.c N τ q h + G τ (q - 2) (h + 1) ζ'
  D : ∀ τ q h ζ ζ' : ℤ, IsSt N τ q h → Zr τ q h ζ → IsSt N τ (q - 1) (h + 2) →
    Zr τ (q - 1) (h + 2) ζ' → (ζ' ≤ ζ ∨ (-2 ≤ ζ ∧ ζ' ≤ ζ + 4)) →
    G τ q h ζ ≤ Pot.c N τ q h + 3 * h + 3 + G τ (q - 1) (h + 2) ζ'
  E : ∀ τ q h ζ : ℤ, IsSt N τ q h → Zr τ q h ζ → IsSt N (τ + 2) q (h - 1) →
    Zr (τ + 2) q (h - 1) (ζ - 2) → G τ q h ζ ≤ G (τ + 2) q (h - 1) (ζ - 2)
  F : ∀ τ q h ζ ζ' : ℤ, τ = 1 ∨ τ = 2 → IsSt N τ q h → Zr τ q h ζ → IsSt N (τ + 1) (q - 1) h →
    Zr (τ + 1) (q - 1) h ζ' → ζ' ≤ ζ →
    G τ q h ζ ≤ (N : ℚ) + h - 2 * q + 3 + G (τ + 1) (q - 1) h ζ'
  B0 : ∀ q h ζ ζ' : ℤ, IsSt N 0 q h → Zr 0 q h ζ → IsSt N 3 q h → Zr 3 q h ζ' → ζ' ≤ ζ →
    G 0 q h ζ ≤ 2 * (N : ℚ) + 3 * h - 3 * q + 1 + G 3 q h ζ'
  frontC : ∀ τ q h ζ z : ℤ, IsSt N τ q h → Zr τ q h ζ → 1 ≤ τ → 1 - τ ≤ ζ → 0 ≤ z → ζ ≤ 2 * z →
    IsSt N (τ - 1) (q - 1) (h + 1) → Zr (τ - 1) (q - 1) (h + 1) ζ →
    G τ q h ζ ≤ 3 * (z : ℚ) + (if τ = 3 then 3 else 0) + G (τ - 1) (q - 1) (h + 1) ζ
  frontA : ∀ τ q h ζ ζ' : ℤ, τ ≤ 2 → IsSt N τ q h → Zr τ q h ζ → IsSt N (τ + 1) q (h + 1) →
    Zr (τ + 1) q (h + 1) ζ' → ζ' ≤ ζ →
    G τ q h ζ ≤ (N : ℚ) + 3 * h - q + (if τ = 0 then 2 else 5) + G (τ + 1) q (h + 1) ζ'
  frontDL : ∀ τ q h ζ ζ' : ℤ, 1 ≤ τ → IsSt N τ q h → Zr τ q h ζ → IsSt N (τ - 1) q (h + 2) →
    Zr (τ - 1) q (h + 2) ζ' → ζ' ≤ ζ + 1 → G τ q h ζ ≤ 3 * (h : ℚ) + q + 3 + G (τ - 1) q (h + 2) ζ'
  frontDR : ∀ τ q h ζ ζ' : ℤ, IsSt N τ q h → Zr τ q h ζ → IsSt N τ (q - 1) (h + 2) →
    Zr τ (q - 1) (h + 2) ζ' → ζ' ≤ ζ →
    G τ q h ζ ≤ Pot.c N τ q h + 3 * h + 3 + G τ (q - 1) (h + 2) ζ'
  q0 : ∀ τ h : ℤ, IsSt N τ 0 h → G τ 0 h (-τ) ≤ 0
  RR : G 3 1 (N - 2) (-2) ≤ 0
  LR : G 0 1 (N - 2) 0 ≤ 6 * (N : ℚ) - 10
  three : G 2 1 (N - 3) (-1) ≤ 0
  RLRR : G 3 2 (N - 4) (-1) ≤ 1

/-- The word of a legitimate configuration (the right side of `legit_iff_word`). -/
def LegitW (w : List Sym) : Prop :=
  letters w ≤ 1 ∨ (letters w = 2 ∧ ∃ u : List Sym, w = u ++ [.R, .L] ∨ w = u ++ [.R])

/-- `β(n)` for the range `9 ≤ n ≤ 70`; `3/5`, the source's value, for all other `n`. -/
def betaOf (n : ℕ) : ℚ :=
  if n = 28 then 7 / 10 else if n = 39 ∨ n = 42 ∨ n = 45 then 16 / 25 else 3 / 5

/-! ### The start (Section 7) -/

/-- `st` of Lemma 6, with the sums evaluated:
`∓(N-1) + Σ_{j=1..q}(N-1-j) - Σ_{j=1..p}(N-1-q-j) + hp`, upper sign for first letter `L`. -/
def st (x : Sym) (N p q h : ℤ) : ℚ :=
  (if x = .L then -((N : ℚ) - 1) else (N : ℚ) - 1)
    + ((q : ℚ) * (N - 1) - q * (q + 1) / 2) - ((p : ℚ) * (N - 1 - q) - p * (p + 1) / 2) + h * p

/-- `U = st + W - (N+11)/3`. -/
def U (x : Sym) (s N p q h : ℤ) : ℚ := st x N p q h + Wref x s N p q - ((N : ℚ) + 11) / 3

/-- `F(n,a)` of the source at `n = N + 1` and `a = A/2`, also for half-integral `a`. -/
def Fh (N A : ℤ) : ℚ :=
  (11 * ((N : ℚ) + 1) ^ 2 - 27 * ((N : ℚ) + 1) - 8
    + (A : ℚ) / 2 * (2 * ((N : ℚ) + 1) + 17 - 21 * ((A : ℚ) / 2))) / 6

/-- The largest `k_0` of (7) for given `τ`: `0, 1/8, 0, -11/8` for `τ = 0, 1, 2, 3`. -/
def k0 (τ : ℤ) : ℚ := if τ = 1 then 1 / 8 else if τ = 3 then -11 / 8 else 0

/-- `F(n,a) + 3a(a-1) + (3/4)[τ odd] - (τ/2)(N-a-τ/2) + k_0`, `a = A/2`: an upper bound of
`U - C_τ(q,h;m)` that depends only on `N`, `τ` and `a = q - 3m - h - τ/2`. -/
def gBase (N τ A : ℤ) : ℚ :=
  Fh N A + 3 * ((A : ℚ) / 2) * ((A : ℚ) / 2 - 1) + Pot.par τ
    - (τ : ℚ) / 2 * ((N : ℚ) - (A : ℚ) / 2 - (τ : ℚ) / 2) + k0 τ

/-- Upper bound of `U - value` for the options `(m,0,Z)`, a function of `N`, `τ`, `a` alone. -/
def g0 (N τ A : ℤ) : ℚ :=
  gBase N τ A - if 1 ≤ A then max 0 (3 * ((A : ℚ) / 2) * ((A : ℚ) / 2 - 1) + Pot.par τ) else 0

/-- Upper bound of `U - value` for the options `(m,1,Z)`, a function of `N`, `τ`, `a` alone. -/
def g1 (β : ℚ) (N τ A : ℤ) : ℚ :=
  gBase N τ A
    - (if 4 ≤ A then max 0 (3 * ((A : ℚ) / 2 - 3 / 2) * ((A : ℚ) / 2 - 5 / 2) + Pot.par (τ + 1)) else 0)
    - max (((N : ℚ) - 3 * ((A : ℚ) / 2) + 5 + 3 * (τ : ℚ) / 2) / 2 + Pot.kap τ)
        (β * ((N : ℚ) - A) + Pot.lam β τ)

/-- Upper bound of `U - CAP`, with `a` taken at `m = 0`. -/
def gC (N τ A : ℤ) : ℚ :=
  gBase N τ A - (11 / 200 * (N : ℚ) ^ 2 - 1 / 2 * (max ((A : ℚ) / 2 - (N : ℚ) / 3) 0) ^ 2)

/-- The numbers `A = 2a` that occur for given `N`, `τ`. -/
def Occ (N τ A : ℤ) : Prop :=
  0 ≤ τ ∧ τ ≤ 3 ∧ A % 3 = N % 3 ∧ A % 2 = τ % 2 ∧ -2 * N - 3 ≤ A ∧ A ≤ 2 * N - 2 - τ

/-! ### The finite check of the start for `9 ≤ n ≤ 70`, in integers (unit `1/1800`, `b = 100β`) -/

/-- `1800 gBase`. -/
def iBase (N τ A : ℤ) : ℤ :=
  300 * (11 * (N + 1) ^ 2 - 27 * (N + 1) - 8) + 75 * A * (4 * (N + 1) + 34 - 21 * A)
    + 1350 * A * (A - 2) + (if τ % 2 = 1 then 1350 else 0) - 450 * τ * (2 * N - A - τ)
    + (if τ = 1 then 225 else if τ = 3 then -2475 else 0)

/-- `1800 g0`. -/
def i0 (N τ A : ℤ) : ℤ :=
  iBase N τ A - if 1 ≤ A then max 0 (1350 * A * (A - 2) + if τ % 2 = 1 then 1350 else 0) else 0

/-- `1800 g1`. -/
def i1 (b N τ A : ℤ) : ℤ :=
  iBase N τ A
    - (if 4 ≤ A then max 0 (1350 * (A - 3) * (A - 5) + if τ % 2 = 1 then 0 else 1350) else 0)
    - max (450 * (2 * N - 3 * A + 10 + 3 * τ) - if τ % 2 = 1 then 900 else 3600)
        (18 * b * (N - A) + if τ % 2 = 1 then 36 * b else 0)

/-- `1800 gC`. -/
def iC (N τ A : ℤ) : ℤ :=
  iBase N τ A - (99 * N ^ 2 - 25 * (max (3 * A - 2 * N) 0) ^ 2)

/-- `6 F(n,a)` for an integer `a`, `n = N + 1`. -/
def iF (N a : ℤ) : ℤ := 11 * (N + 1) ^ 2 - 27 * (N + 1) - 8 + a * (2 * (N + 1) + 17 - 21 * a)

/-- An admissible `a` at which `F(n,a)` is the maximum, for `9 ≤ n ≤ 70`. -/
def aStar (n : ℕ) : ℤ :=
  let r : ℤ := (2 * ((n : ℤ) - 1)) % 3
  if 21 * (r + 3) ≤ n + 40 then r + 3 else r

/-- `100 β(n)`. -/
def bOf (n : ℕ) : ℤ := if n = 28 then 70 else if n = 39 ∨ n = 42 ∨ n = 45 then 64 else 60

/-- The check at one `n`: `F(n,0)`, `g0`, `g1`, `gC` are less than `F(n,a*) + 1` for all `τ` and all
`A = 2a` with the right parity and residue in the range of `Occ`. -/
def startOk (n : ℕ) : Bool :=
  let N : ℤ := (n : ℤ) - 1
  let l : ℤ := 300 * iF N (aStar n) + 1800
  decide (300 * iF N 0 < l) &&
  (List.range 4).all fun t => (List.range (4 * n)).all fun j =>
    let τ : ℤ := t
    let A : ℤ := (j : ℤ) - 2 * N - 3
    !(decide (A % 3 = N % 3) && decide (A % 2 = τ % 2) && decide (A ≤ 2 * N - 2 - τ)) ||
      (decide (i0 N τ A < l) && decide (i1 (bOf n) N τ A < l) && decide (iC N τ A < l))

/-! ### Tables for `n = 10, 11, 13, 16, 19, 22, 25` -/

/-- The table for the seven values of `n` (empty for others). -/
def tabOf (n : ℕ) : List (List (List ℕ)) :=
  if n = 10 then T10 else if n = 11 then T11 else if n = 13 then T13 else if n = 16 then T16
  else if n = 19 then T19 else if n = 22 then T22 else if n = 25 then T25 else []

/-- The packed row of values at `(τ,q,h)`. -/
def tabRow (T : List (List (List ℕ))) (τ q h : ℤ) : ℕ :=
  ((T.getD τ.toNat []).getD q.toNat []).getD h.toNat 0

/-- The value at `ζ2`: digit `ζ2 + τ` in base 256, minus 64. -/
def digit (r : ℕ) (j : ℤ) : ℤ := ((r / 256 ^ j.toNat % 256 : ℕ) : ℤ) - 64

/-- The function given by a table. -/
def tabG (T : List (List (List ℕ))) (τ q h ζ2 : ℤ) : ℚ := (digit (tabRow T τ q h) (ζ2 + τ) : ℚ)

/-- `IsSt` as a boolean. -/
def isStB (N τ q h : ℤ) : Bool :=
  decide (0 ≤ τ) && decide (τ ≤ 3) && decide (0 ≤ q) && decide (0 ≤ h) && decide (q + h ≤ N - 1) &&
    decide (h ≤ N - 2) && decide ((N - 1 - 2 * q - h) % 3 = if τ = 1 then 1 else if τ = 2 then 0 else 2)

/-- One line of `GoodPot` at a state with row `r`, for all `ζ2 = j - τ` with `j < k`: if the state
`(τ',q',h')` after occurs, then `G(before) ≤ cost + G(after)` at the largest `ζ2'` allowed there that
is at most `ζ2 + d`, provided there is one. The line is skipped at `ζ2 < lo`. -/
def lineOk (T : List (List (List ℕ))) (N τ : ℤ) (r k : ℕ) (τ' q' h' d lo : ℤ) (cost : ℤ → ℤ) : Bool :=
  !isStB N τ' q' h' ||
    let r' := tabRow T τ' q' h'
    (List.range k).all fun j =>
      let ζ : ℤ := (j : ℤ) - τ
      let y : ℤ := min (ζ + d) (min (2 * h') (q' - τ'))
      decide (ζ < lo) || decide (y < -τ') || decide (digit r j ≤ cost ζ + digit r' (y + τ'))

/-- All lines of `GoodPot` at the state `(τ,q,h)`. -/
def stateOk (T : List (List (List ℕ))) (N τ q h : ℤ) : Bool :=
  let r := tabRow T τ q h
  let k : ℕ := (min (2 * h) (q - τ) + τ + 1).toNat
  let c : ℤ := N + 3 * h - 3 * q + 5 + 3 * τ
  lineOk T N τ r k τ q h (-1) (-τ) (fun _ => 0) &&
  lineOk T N τ r k τ (q + 1) (h + 1) 1 (-τ) (fun _ => 0) &&
  lineOk T N τ r k τ (q + 1) (h + 1) 2 0 (fun ζ => if ζ % 2 = 0 then 3 * (h - ζ / 2) else 1000) &&
  lineOk T N τ r k τ (q - 2) (h + 1) 2 (-τ) (fun _ => c) &&
  lineOk T N τ r k τ (q - 1) (h + 2) 0 (-τ) (fun _ => c + 3 * h + 3) &&
  lineOk T N τ r k τ (q - 1) (h + 2) 4 (-2) (fun _ => c + 3 * h + 3) &&
  lineOk T N τ r k (τ + 2) q (h - 1) (-2) (-τ) (fun _ => 0) &&
  (!(decide (τ = 1) || decide (τ = 2)) ||
    lineOk T N τ r k (τ + 1) (q - 1) h 0 (-τ) (fun _ => N + h - 2 * q + 3)) &&
  (!decide (τ = 0) || lineOk T N τ r k 3 q h 0 (-τ) (fun _ => 2 * N + 3 * h - 3 * q + 1)) &&
  lineOk T N τ r k (τ - 1) (q - 1) (h + 1) 0 (1 - τ)
    (fun ζ => 3 * max 0 ((ζ + 1) / 2) + if τ = 3 then 3 else 0) &&
  lineOk T N τ r k (τ + 1) q (h + 1) 0 (-τ) (fun _ => N + 3 * h - q + if τ = 0 then 2 else 5) &&
  lineOk T N τ r k (τ - 1) q (h + 2) 1 (-τ) (fun _ => 3 * h + q + 3) &&
  (!decide (q = 0) || decide (digit r 0 ≤ 0))

/-- The start bound at a state, times `1800`: (7) with `m = 0` at the largest `ζ2`, less than
`F(n,a*) + 1`. For `q = 0` and first letter `L` (possible only if `τ ≤ 2`) the term `h` is added. -/
def stateStart (T : List (List (List ℕ))) (N l τ q h : ℤ) : Bool :=
  decide (iBase N τ (2 * q - 2 * h - τ) - 1800 * h ^ 2 + (if q = 0 ∧ τ ≤ 2 then 1800 * h else 0)
    - 1800 * digit (tabRow T τ q h) (min (2 * h) (q - τ) + τ) < 300 * l + 1800)

/-- The check of a table for `n` machines: `GoodPot` and the start bound. -/
def tabOk (n : ℕ) (T : List (List (List ℕ))) : Bool :=
  let N : ℤ := (n : ℤ) - 1
  let l : ℤ := iF N (aStar n)
  decide (digit (tabRow T 3 1 (N - 2)) 1 ≤ 0) && decide (digit (tabRow T 0 1 (N - 2)) 0 ≤ 6 * N - 10) &&
  decide (digit (tabRow T 2 1 (N - 3)) 1 ≤ 0) && decide (digit (tabRow T 3 2 (N - 4)) 2 ≤ 1) &&
  (List.range 4).all fun t => (List.range n).all fun q => (List.range (n - q)).all fun h =>
    !isStB N t q h || (stateOk T N t q h && stateStart T N l t q h)

end DijkstraThree.Up
