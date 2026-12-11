/-
# A computable twin of the C_k-process, and small-case checks

`Twin` is an independent executable implementation (adjacency matrices of `Bool`, depth-first
search for simple paths). NOTHING is proved about it, in particular not that it agrees with
`Cycbp.step` / `Cycbp.runTime`; it exists so that the definitions and the imported statements can be
compared with the Python/C++ oracle tables of `Cycle_Bootstrap_Trees/data/` by eye and by `#guard`.
Every `#guard` below fails the build if its value disagrees with the expected one.

Status: 0 `sorry`, 0 `axiom`.
-/
import FMS1.Cycbp.Basic

namespace Cycbp.Twin

/-- An adjacency matrix on vertices `0, …, n-1`. -/
abbrev Mat := Array (Array Bool)

def Mat.adj (A : Mat) (x y : Nat) : Bool := (A.getD x #[]).getD y false

def Mat.size' (A : Mat) : Nat := A.size

/-- Is there a simple path from `cur` to `y` with exactly `rem` more edges, avoiding `visited`? -/
def go (A : Mat) (y : Nat) : Nat → Nat → Nat → Bool
  | 0, cur, _ => cur == y
  | rem + 1, cur, visited =>
    (List.range A.size).any fun w =>
      A.adj cur w && !visited.testBit w && go A y rem w (visited ||| (1 <<< w))

/-- A simple path on exactly `k` vertices from `x` to `y`. -/
def hasKPath (A : Mat) (k x y : Nat) : Bool :=
  k ≥ 1 && go A y (k - 1) x (1 <<< x)

def step (k : Nat) (A : Mat) : Mat :=
  (Array.range A.size).map fun x => (Array.range A.size).map fun y =>
    A.adj x y || (x != y && hasKPath A k x y)

/-- τ_k with fuel; returns the least `i ≤ fuel` with `A_i = A_{i+1}`. -/
def tauAux (k : Nat) : Nat → Mat → Nat → Nat
  | 0, _, i => i
  | fuel + 1, A, i => let B := step k A; if B == A then i else tauAux k fuel B (i + 1)

def tau (k : Nat) (A : Mat) : Nat := tauAux k (A.size * A.size + 1) A 0

/-- The graph after `t` rounds. -/
def iter (k : Nat) : Nat → Mat → Mat
  | 0, A => A
  | t + 1, A => iter k t (step k A)

def isComplete (A : Mat) : Bool :=
  (List.range A.size).all fun x => (List.range A.size).all fun y => x == y || A.adj x y

def ofEdges (n : Nat) (es : List (Nat × Nat)) : Mat :=
  (Array.range n).map fun x => (Array.range n).map fun y =>
    es.any fun (a, b) => (a == x && b == y) || (a == y && b == x)

/-- `P_n`: vertices `0..n-1`, edges `{i, i+1}` (as `pathGraph n`). -/
def path (n : Nat) : Mat := ofEdges n ((List.range (n - 1)).map fun i => (i, i + 1))

/-- The lollipop `L_k` of Lemma C (vertices `p_1..p_k` ↦ `0..k-1`): the path plus the chord `p_1 p_3`. -/
def lollipop (k : Nat) : Mat :=
  ofEdges k ((0, 2) :: (List.range (k - 1)).map fun i => (i, i + 1))

/-- The graph on `n` vertices whose edge set is coded by the bits of `code` (pairs in lex order). -/
def ofCode (n code : Nat) : Mat :=
  let pairs := (List.range n).flatMap fun x => ((List.range n).filter (x < ·)).map fun y => (x, y)
  ofEdges n ((pairs.zipIdx.filter fun (_, i) => code.testBit i).map Prod.fst)

/-- Brute-force M_{C_k}(n) over all labelled graphs on `n` vertices. -/
def maxTau (k n : Nat) : Nat :=
  (List.range (2 ^ (n * (n - 1) / 2))).foldl (fun m c => max m (tau k (ofCode n c))) 0

/-- r(n,k) by the computable form `Nat.clog` (equal to `Cycbp.r` by `Cycbp.r_eq_clog`). -/
def rC (n k : Nat) : Nat := Nat.clog (k - 1) (n + Cycbp.F k)

def formula (k n : Nat) : Nat := max ((k + 1) / 2) (rC n k)

def connected (A : Mat) : Bool := Id.run do
  let n := A.size
  if n == 0 then return true
  let mut seen : Nat := 1
  for _ in List.range n do
    for x in List.range n do
      if seen.testBit x then
        for y in List.range n do
          if A.adj x y then seen := seen ||| (1 <<< y)
  return (List.range n).all seen.testBit

/-- `A` contains a copy of `C_k`: an edge `xy` plus a simple path on `k` vertices from `x` to `y`. -/
def hasCk (A : Mat) (k : Nat) : Bool :=
  (List.range A.size).any fun x => (List.range A.size).any fun y => A.adj x y && hasKPath A k x y

/-! ## Checks against `Cycle_Bootstrap_Trees/data/TAU_TABLE.md` (row "P" = τ_k(P_n)) -/

-- k = 5, n = 5..16
#guard (List.range 12).map (fun i => tau 5 (path (i + 5))) = [1, 3, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3]
-- k = 7, n = 7..16
#guard (List.range 10).map (fun i => tau 7 (path (i + 7))) = [1, 4, 3, 3, 3, 2, 2, 3, 3, 3]
-- k = 9, n = 9..16
#guard (List.range 8).map (fun i => tau 9 (path (i + 9))) = [1, 4, 3, 3, 3, 3, 3, 2]

-- r(n,k) rows of TAU_TABLE: k = 5, n = 5..16 and k = 7, n = 7..16
#guard (List.range 12).map (fun i => rC (i + 5) 5) = [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3]
#guard (List.range 10).map (fun i => rC (i + 7) 7) = [2, 2, 2, 2, 2, 2, 2, 3, 3, 3]
-- the jumps of r at k = 5: r = 3 exactly for 10 ≤ n ≤ 57, r(58,5) = 4 (S1: ⌈log₄(n+7)⌉)
#guard rC 9 5 = 2 ∧ rC 10 5 = 3 ∧ rC 57 5 = 3 ∧ rC 58 5 = 4

/-! ## Lemma C: τ_k(L_k) = (k+1)/2 (oracle remark R1.4(i), k = 5..13) -/
#guard [5, 7, 9, 11].map (fun k => tau k (lollipop k)) = [3, 4, 5, 6]

/-! ## The headline at k = 5, n = 5, 6, by brute force over all labelled graphs -/
#guard maxTau 5 5 = formula 5 5   -- = 3
#guard maxTau 5 6 = formula 5 6   -- = 3

/-! ## The path proposition (AUDIT_REPORT §3; replaces Part I Prop 6.5, which is no longer used)
For odd k ≥ 5, b = k − 1, n ≥ 2b, i ≥ 2 and x < y < n: `xy` is an edge of P_n^i iff
b^i − (y − x) ∈ Σ = {α(k−2) + βk : α, β ≥ 0} (as an integer: false when y − x > b^i). -/

/-- `X ∈ Σ = {α(k−2) + βk}`. -/
def inSigma (k X : Nat) : Bool :=
  (List.range (X / (k - 2) + 1)).any fun a => (X - a * (k - 2)) % k == 0

/-- The proposition on `P_n` after round `i`, checked on every pair. -/
def pathProp (k n i : Nat) : Bool :=
  let A := iter k i (path n)
  (List.range n).all fun x => (List.range n).all fun y =>
    !(x < y) || (A.adj x y == (y - x ≤ (k - 1) ^ i && inSigma k ((k - 1) ^ i - (y - x))))

#guard (List.range 23).all fun j => pathProp 5 (8 + j) 2 && pathProp 5 (8 + j) 3   -- k = 5, n = 8..30
#guard (List.range 11).all fun j => pathProp 7 (12 + j) 2 && pathProp 7 (12 + j) 3 -- k = 7, n = 12..22
-- consequence: P_n^2 is complete iff n ≤ b² − F (k = 5: n ≤ 9)
#guard isComplete (iter 5 2 (path 9)) && !isComplete (iter 5 2 (path 10))
-- F itself is not in Σ, every X > F up to 200 is (k = 5, 7, 9)
#guard [5, 7, 9].all fun k => !inSigma k (Cycbp.F k) &&
  (List.range 200).all fun j => inSigma k (Cycbp.F k + 1 + j)

/-! ## Lemma 3.5 at k = 5, all labelled graphs on 6 vertices: connected + contains C_5 ⇒ percolates -/
#guard (List.range (2 ^ 15)).all fun c =>
  let A := ofCode 6 c
  !(connected A && hasCk A 5) || isComplete (iter 5 (tau 5 A) A)
-- and order exactly k is excluded for a reason: C_5 itself is stable and not complete
#guard tau 5 (ofEdges 5 [(0,1),(1,2),(2,3),(3,4),(4,0)]) = 0

end Cycbp.Twin
