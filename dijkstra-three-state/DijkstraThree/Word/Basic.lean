import DijkstraThree.Defs.Legit
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# The word of a configuration

PROOF.md, Section 1. With `N = n - 1`, position `j` (`1 ≤ j ≤ N`) of the source is list index
`j - 1`. In a word `u ++ a :: v` the letter `a` is at position `j = u.length + 1` and
`N - j = v.length`; the gap of an `R` in `u ++ R :: v` is the number of `O` in `v`.
So positions never have to be subtracted.
-/

namespace DijkstraThree

/-- An entry of a word: a hole `O`, or one of the letters `L`, `R`. -/
inductive Sym : Type
  | O | L | R
  deriving DecidableEq, Repr

/-- `L` counts `1`, `R` counts `-1`, a hole counts `0`. -/
def Sym.sgn : Sym → ℤ
  | .O => 0
  | .L => 1
  | .R => -1

/-- The entry for a difference `d = x_j - x_{j-1}`: `1` is `L`, `-1` is `R`, `0` is a hole. -/
def symOf (d : ZMod 3) : Sym :=
  if d = 1 then .L else if d = -1 then .R else .O

/-- The word of a configuration: index `j` (from `0`) holds the entry for `x_{j+1} - x_j`. Its
length is `n - 1`. -/
def word {n : ℕ} (x : Config n) : List Sym :=
  (List.range (n - 1)).map fun j => symOf (cell x (j + 1) - cell x j)

/-- The number of letters (`L` or `R`) of a word. -/
def letters (w : List Sym) : ℕ := w.count .L + w.count .R

/-- `#L - #R`, in the integers. -/
def bal (w : List Sym) : ℤ := (w.map Sym.sgn).sum

/-- The source's `s = #L - #R (mod 3)`, as an integer in `{0, 1, 2}`. -/
def sMod (w : List Sym) : ℤ := bal w % 3

/-- `Pos`: the sum of `N - j` over the `L` minus the sum of `N - j` over the `R`, in the integers.
`N - j` is the number of entries after position `j`. -/
def wPos : List Sym → ℤ
  | [] => 0
  | a :: v => a.sgn * (v.length : ℤ) + wPos v

/-- The kinds of steps on words. -/
inductive Event : Type
  | move | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- `WStepE e W w w'`: the word `w` becomes `w'` by one event of kind `e` and weight `W`.
`sMod` is taken of the whole word before the step. The weights are those of Lemma 2:
`A` at `y` has `3(N-y)`, `C` at `y` has `-3(N-y-1)`, `B` has `2N-1`, `E` and `F` have `1`. -/
inductive WStepE : Event → ℤ → List Sym → List Sym → Prop
  | moveR (u v : List Sym) : WStepE .move 0 (u ++ .R :: .O :: v) (u ++ .O :: .R :: v)
  | moveL (u v : List Sym) : WStepE .move 0 (u ++ .O :: .L :: v) (u ++ .L :: .O :: v)
  | A (u v : List Sym) :
      WStepE .A (3 * ((v.length : ℤ) + 1)) (u ++ .L :: .L :: v) (u ++ .R :: .O :: v)
  | C (u v : List Sym) :
      WStepE .C (-3 * (v.length : ℤ)) (u ++ .R :: .R :: v) (u ++ .O :: .L :: v)
  | D (u v : List Sym) : WStepE .D 0 (u ++ .R :: .L :: v) (u ++ .O :: .O :: v)
  | B (v : List Sym) : WStepE .B (2 * (v.length : ℤ) + 1) (.L :: v) (.R :: v)
  | E (u : List Sym) (h : sMod (u ++ [.O]) = 0) : WStepE .E 1 (u ++ [.O]) (u ++ [.L])
  | F (u : List Sym) (h : sMod (u ++ [.R]) = 2) : WStepE .F 1 (u ++ [.R]) (u ++ [.L])

/-- One step on words, of any kind. -/
def WStep (w w' : List Sym) : Prop := ∃ e W, WStepE e W w w'

/-- `1` if the first entry is `L` (the bottom machine is enabled), else `0`. -/
def enFront : List Sym → ℕ
  | .L :: _ => 1
  | _ => 0

/-- The number of adjacent pairs `(a, b)` with `a = R` or `b = L`, that is, of enabled middle
machines. -/
def enMid : List Sym → ℕ
  | a :: b :: v => (if a = .R ∨ b = .L then 1 else 0) + enMid (b :: v)
  | _ => 0

/-- `1` if the last entry is a hole and `s = 0`, or is `R` and `s = 2` (the top machine is
enabled), else `0`. -/
def enTop (w : List Sym) : ℕ :=
  if (w.getLast? = some .O ∧ sMod w = 0) ∨ (w.getLast? = some .R ∧ sMod w = 2) then 1 else 0

/-- The number of enabled machines, read off the word. -/
def enCount (w : List Sym) : ℕ := enFront w + enMid w + enTop w

end DijkstraThree
