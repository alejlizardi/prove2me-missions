import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Lattice.Fold

/-!
# The potential of Section 4 (pure arithmetic)

Conventions.
* All indices are integers. `N`, `q`, `h`, `m`, `u` are as in the source; `e` is `0` or `1`.
* Half-integers are doubled and stored as integers: `ζ2 = 2ζ`, `Z2 = 2Z`, `H2 = 2H`, `X2 = 2X`.
* Values are rational numbers, so subtraction and division are exact.
* `β` is the coefficient in the second term of `c'`; the source has `β = 3/5`.
-/

namespace DijkstraThree.Pot

/-- `Q(u,H,X) = 3(u^2 - u + uH - 2XH - 3uX + 3X^2 + X)` at `H = H2/2`, `X = X2/2`. -/
def Q (u H2 X2 : ℤ) : ℚ :=
  3 * ((u : ℚ) ^ 2 - u + u * (H2 / 2) - 2 * (X2 / 2) * (H2 / 2) - 3 * u * (X2 / 2)
    + 3 * ((X2 : ℚ) / 2) ^ 2 + X2 / 2)

/-- The parity term `(3/4)[τ odd]`. -/
def par (τ : ℤ) : ℚ := if τ % 2 = 1 then 3 / 4 else 0

/-- The raw value `Q(u, h + τ/2, Z + τ/2) + (3/4)[τ odd]`, with `Z = Z2/2`. -/
def raw (τ u h Z2 : ℤ) : ℚ := Q u (2 * h + τ) (Z2 + τ) + par τ

/-- `E_τ(u,h,Z)`: `0` if `u = 0`, else `max(0, raw value)`. Used for `0 ≤ u`, `0 ≤ τ ≤ 4` and
`Z + τ/2 ≤ u/2`. -/
def E (τ u h Z2 : ℤ) : ℚ := if u ≤ 0 then 0 else max 0 (raw τ u h Z2)

/-- `c_τ(q,h) = N + 3h - 3q + 5 + 3τ`. -/
def c (N τ q h : ℤ) : ℚ := (N : ℚ) + 3 * h - 3 * q + 5 + 3 * τ

/-- `κ_τ`: `-2` for `τ` even, `-1/2` for `τ` odd. -/
def kap (τ : ℤ) : ℚ := if τ % 2 = 1 then -1 / 2 else -2

/-- `λ_τ`: `0` for `τ` even, `2β` for `τ` odd (the source's `6/5` when `β = 3/5`). -/
def lam (β : ℚ) (τ : ℤ) : ℚ := if τ % 2 = 1 then 2 * β else 0

/-- `c'_τ(q,h) = max(c_τ(q,h)/2 + κ_τ, β(N + 2(h - q) + τ) + λ_τ)`. -/
def c' (β : ℚ) (N τ q h : ℤ) : ℚ :=
  max (c N τ q h / 2 + kap τ) (β * ((N : ℚ) + 2 * ((h : ℚ) - q) + τ) + lam β τ)

/-- `C_τ(q,h;m) = m c_τ(q,h) + 9m(m-1)/2`. -/
def C (N τ q h m : ℤ) : ℚ := (m : ℚ) * c N τ q h + 9 * (m : ℚ) * ((m : ℚ) - 1) / 2

/-- `(m,e,Z)` with `Z = Z2/2` is an option at `(τ,q,h,ζ)`, `ζ = ζ2/2`: `m ≥ 0`, `e ∈ {0,1}`,
`q - 2m - e ≥ 0`, `Z ≤ ζ + m` and `Z ≤ (q - 2m - τ)/2 - e`. -/
def IsOption (τ q ζ2 m e Z2 : ℤ) : Prop :=
  0 ≤ m ∧ (e = 0 ∨ e = 1) ∧ 0 ≤ q - 2 * m - e ∧ Z2 ≤ ζ2 + 2 * m ∧ Z2 ≤ q - 2 * m - τ - 2 * e

/-- The value of the option `(m,e,Z)`:
`C_τ(q,h;m) + e c'_τ(q-2m,h+m) + E_{τ+e}(q-2m-e,h+m,Z)`. -/
def val (β : ℚ) (N τ q h m e Z2 : ℤ) : ℚ :=
  C N τ q h m + (e : ℚ) * c' β N τ (q - 2 * m) (h + m) + E (τ + e) (q - 2 * m - e) (h + m) Z2

/-- `w = q - h - τ/2 - N/3`. -/
def w (N τ q h : ℤ) : ℚ := (q : ℚ) - h - (τ : ℚ) / 2 - (N : ℚ) / 3

/-- `CAP(τ,q,h) = (11/200)N^2 - (1/2) max(w,0)^2`. -/
def CAP (N τ q h : ℤ) : ℚ := 11 / 200 * (N : ℚ) ^ 2 - 1 / 2 * (max (w N τ q h) 0) ^ 2

/-- `F(τ,q,h,ζ) ≤ r`, written without the minimum: `CAP ≤ r` or some option has value `≤ r`. -/
def FLe (β : ℚ) (N τ q h ζ2 : ℤ) (r : ℚ) : Prop :=
  CAP N τ q h ≤ r ∨ ∃ m e Z2 : ℤ, IsOption τ q ζ2 m e Z2 ∧ val β N τ q h m e Z2 ≤ r

/-- The value of the best option with given `m`, `e` (the largest allowed `Z`), and `CAP` when
`q - 2m - e < 0`. -/
def bestVal (β : ℚ) (N τ q h ζ2 m e : ℤ) : ℚ :=
  if 0 ≤ q - 2 * m - e then
    val β N τ q h m e (min (ζ2 + 2 * m) (q - 2 * m - τ - 2 * e))
  else CAP N τ q h

/-- `F(τ,q,h,ζ) = min(V, CAP)`, a minimum over `m ≤ q/2` and `e ∈ {0,1}`. -/
def F (β : ℚ) (N τ q h ζ2 : ℤ) : ℚ :=
  (Finset.range (q.toNat / 2 + 1)).inf' Finset.nonempty_range_add_one fun m =>
    min (CAP N τ q h) (min (bestVal β N τ q h ζ2 m 0) (bestVal β N τ q h ζ2 m 1))

/-- The inequality on which event F depends, and the only one in which the choice of `β` matters
beyond `3/5 ≤ β ≤ 7/10`. For an option `(m,0,Z')` after the event: either the option `(m,1,Z')`
before is good enough, or the value after (bounded below through `E ≥ (3/4)u^2 - (3/2)u`) plus the
cost `N + h - 2q + 3` is at least `CAP` before. -/
def FIneq (β : ℚ) (N : ℤ) : Prop :=
  ∀ τ q h m : ℤ, (τ = 1 ∨ τ = 2) → 0 ≤ h → 0 ≤ m → 2 * m + 1 ≤ q → q + h ≤ N - 1 →
    c' β N τ (q - 2 * m) (h + m) ≤ (N : ℚ) + h - 2 * q + 3 + 6 * m ∨
    CAP N τ q h ≤ (N : ℚ) + h - 2 * q + 3 + C N (τ + 1) (q - 1) h m
      + (3 / 4 * ((q : ℚ) - 1 - 2 * m) ^ 2 - 3 / 2 * ((q : ℚ) - 1 - 2 * m))

/-- The finite check behind `FIneq` at single values of `N`, with `b = 100β`: `100` times the constant
term `A`, where `A - (2β-1)h` is cost `+ 6m` minus the second term of `c'` in `FIneq`
(`τ = 1` or `2`). -/
def fA (b N τ q m : ℤ) : ℤ :=
  (100 - b) * N - (200 - 2 * b) * q + (600 - 6 * b) * m + 300 - b * τ - (if τ = 1 then 2 * b else 0)

/-- `200` times the constant term `B`, where `B + (3m+1)h` is the right side minus `(11/200)N^2` in the
second alternative of `FIneq`. -/
def fB (N τ q m : ℤ) : ℤ :=
  200 * (N - 2 * q + 3 + m * (N - 3 * q + 11 + 3 * τ)) + 900 * m * (m - 1)
    + 150 * (q - 1 - 2 * m) ^ 2 - 300 * (q - 1 - 2 * m) - 11 * N ^ 2

end DijkstraThree.Pot
