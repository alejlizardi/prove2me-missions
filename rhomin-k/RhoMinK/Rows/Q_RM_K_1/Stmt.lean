/-
# Q-RM-K.1 — Theorem TOWER: three colours are polylogarithmic (fidelity set: statement only)

Ledger row (rhomin, Q-RM-K.1, written proof `RM-K/FINDINGS.md#R1.6`; claim as clarified by the p2
gate w-407 on 2026-12-11):
  claim: Theorem TOWER: for every d >= 0 there are three Hamiltonian paths on N_d = 9*2^d - 7
    vertices with common ends u, v such that the longest PC u-v path (the crossing number c) has
    <= 9d+2 vertices and rho <= 9d^2+2d+2. Built by substituting copies recursively into the two
    tripled common edges X={2,9}, Y={5,10} of the 11-vertex gadget G1 (H1=0,1,2,9,3,4,5,10,6,7,8;
    H2=0,4,10,5,3,1,9,2,6,7,8; H3=0,7,2,9,1,3,4,5,10,6,8; u=0, v=8), in which no PC path from 0 to
    8 uses both X and Y (Fact G, finite check, reproduced by three independent programs). Chaining
    towers of decreasing depth and one tripled path at cut vertices (Lemma SER) gives
    rho_min^{(3)}(n) <= 18 (log2 n)^2 for all n >= 2.
  scope: k = 3 colours; all n >= 2; modulo the finite check Fact G.

Reading (definitions in `RhoMinK.Defs.Basic` and `RhoMinK.Defs.Tower`). The statement is the
conjunction of three sentences, one for each assertion of the claim.
* (G) Fact G, as the claim states it for G₁: `FactG` (no PC path of G₁ from 0 to 8 uses both X and
  Y). The scope's "modulo the finite check Fact G" is NOT turned into a hypothesis: Fact G is a
  closed finite statement, so it is stated as a conjunct to be proved; this is at least as strong
  as "Fact G → the rest".
* (TOWER) For every `d` there are three Hamiltonian paths `H` on `Fin N_d`, `N_d = 9·2^d − 7` (the
  natural subtraction is exact: `9·2^d ≥ 9`), and vertices `u`, `v` that are the common ends:
  every `H i` starts at `u` (position 0) and ends at `v` (position `N_d − 1`). Fixing the direction
  "from u to v" loses nothing: the reversed order is the same path. Then every PC path from `u` to
  `v` has at most `9d + 2` vertices (crossing number `c ≤ 9d + 2`), and `ρ(H) ≤ 9d² + 2d + 2`.
  The sentence "Built by substituting copies recursively into X, Y of G₁" names the construction
  of the written proof (the tower 𝒪_d); it is the method, not part of the assertion, and the
  statement asks only for existence, as Theorem TOWER (i) of R1.6 does. The tower appears below as
  check data only.
* (POLYLOG) `ρ_min^{(3)}(n) ≤ 18 (log₂ n)²` for all `n ≥ 2`, stated without logarithm or real
  number: for all natural `p`, `q` with `n^q < 2^p` (i.e. `p/q > log₂ n`, for `q ≥ 1`),
  `ρ_min^{(3)}(n) · q² ≤ 18 p²`. Equivalence, for `n ≥ 2` and `x = log₂ n ≥ 1`:
  (⇒) `n^q < 2^p` gives `xq < p`, so `ρ q² ≤ 18 x² q² ≤ 18 p²`.
  (⇐) if `ρ > 18 x²`, pick a rational `p/q` (`q ≥ 1`) with `x < p/q < √(ρ/18)`: then `n^q < 2^p`
  and `ρ q² > 18 p²`. (For `q = 0` the conclusion `0 ≤ 18 p²` is trivially true.)
  Checked numerically below against the floating-point form on a range.

Axioms: none. The written proof (R1.6: Fact G, Lemmas B, C, SER, the recurrences) cites no
ledger row; Fact G is a finite check, to be done in the proof.

Below the statement: small-case checks of the definitions against the program's data (no proof of
the statement, no `sorry`). The DFS helpers `toPerm?`, `rhoDfs`, `crossDfs`, `colTab` come from
the pinned file `Q_RM_K_2/Stmt.lean`, where they are checked against the definitions.
-/
import RhoMinK.Defs.Basic
import RhoMinK.Defs.Tower
import RhoMinK.Rows.Q_RM_K_2.Stmt
import Mathlib.Data.Fin.VecNotation

namespace RhoMinK

/-- **Q-RM-K.1 (Theorem TOWER).**
* (G) Fact G: no PC path of the gadget G₁ from 0 to 8 uses both `X = {2, 9}` and `Y = {5, 10}`;
* (TOWER) for every `d ≥ 0` there are three Hamiltonian paths on `N_d = 9·2^d − 7` vertices with
  common ends `u` (all start there) and `v` (all end there) such that every PC `u`–`v` path has at
  most `9d + 2` vertices and `ρ ≤ 9d² + 2d + 2`;
* (POLYLOG) for every `n ≥ 2`, `ρ_min^{(3)}(n) ≤ 18 (log₂ n)²`, written as: for all `p`, `q` with
  `n^q < 2^p`, `ρ_min^{(3)}(n) · q² ≤ 18 p²`. -/
def Stmt_Q_RM_K_1 : Prop :=
  FactG ∧
  (∀ d : ℕ, ∃ (H : Fin 3 → Equiv.Perm (Fin (9 * 2 ^ d - 7))) (u v : Fin (9 * 2 ^ d - 7)),
      (∀ i : Fin 3, (H i u).val = 0 ∧ (H i v).val + 1 = 9 * 2 ^ d - 7) ∧
      (∀ l : List (Fin (9 * 2 ^ d - 7)), IsUVPC H u v l → l.length ≤ 9 * d + 2) ∧
      rhoK H ≤ 9 * d ^ 2 + 2 * d + 2) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ p q : ℕ, n ^ q < 2 ^ p → rhoMinK 3 n * q ^ 2 ≤ 18 * p ^ 2)

/-! ## Small-case checks (not part of the statement) -/

-- `N_d = 9·2^d − 7` for d = 0..5 (the corpus: 2, 11, 29, 65, 137, 281), and the two bounds.
#eval (List.range 6).map fun d => (9 * 2 ^ d - 7, 9 * d + 2, 9 * d ^ 2 + 2 * d + 2)
-- [(2, 2, 2), (11, 11, 13), (29, 20, 42), (65, 29, 89), (137, 38, 154), (281, 47, 237)]

-- G₁ visits the orders of the corpus (colour i = H_{i+1}).
example : (List.finRange 3).map (fun i => (List.finRange 11).map (G1 i).symm) =
    [[0, 1, 2, 9, 3, 4, 5, 10, 6, 7, 8], [0, 4, 10, 5, 3, 1, 9, 2, 6, 7, 8],
     [0, 7, 2, 9, 1, 3, 4, 5, 10, 6, 8]] := by decide

-- u = 0, v = 8 are the common ends (positions 0 and 10 on every colour); X = {2, 9} and
-- Y = {5, 10} are edges of all three colours, and no other pair is.
example : ∀ i : Fin 3, (G1 i 0).val = 0 ∧ (G1 i 8).val + 1 = 11 := by decide
example : ∀ i : Fin 3, KAdj G1 i 2 9 ∧ KAdj G1 i 5 10 := by decide
example : ∀ a b : Fin 11, a < b → (∀ i : Fin 3, KAdj G1 i a b) → (a = 2 ∧ b = 9) ∨ (a = 5 ∧ b = 10) := by
  decide

-- `UsesEdge` reads a step in either direction and only consecutive pairs.
example : UsesEdge [(0 : Fin 11), 1, 2, 9, 3] 2 9 ∧ UsesEdge [(0 : Fin 11), 1, 9, 2, 3] 2 9 ∧
    ¬ UsesEdge [(0 : Fin 11), 2, 1, 9, 3] 2 9 := by decide

-- PC paths of G₁ from 0 to 8 exist that use X alone and Y alone (so Fact G is not vacuous), and a
-- PC Hamiltonian path from 0 to 8 exists (crossing number c(𝒪₁) = c(G₁) = 11 = 9·1 + 2; it uses
-- Y, not X).
example : IsUVPC G1 0 8 [0, 1, 3, 9, 2, 7, 6, 8] ∧ UsesEdge [(0 : Fin 11), 1, 3, 9, 2, 7, 6, 8] 2 9 ∧
    ¬ UsesEdge [(0 : Fin 11), 1, 3, 9, 2, 7, 6, 8] 5 10 := by decide
example : IsUVPC G1 0 8 [0, 1, 3, 4, 5, 10, 6, 2, 7, 8] ∧
    ¬ UsesEdge [(0 : Fin 11), 1, 3, 4, 5, 10, 6, 2, 7, 8] 2 9 ∧
    UsesEdge [(0 : Fin 11), 1, 3, 4, 5, 10, 6, 2, 7, 8] 5 10 := by decide
example : IsUVPC G1 0 8 [0, 1, 9, 3, 4, 5, 10, 6, 2, 7, 8] ∧
    ¬ UsesEdge [(0 : Fin 11), 1, 9, 3, 4, 5, 10, 6, 2, 7, 8] 2 9 := by decide
-- A step may not repeat a colour: 0 –(colour 0)– 1 –(colour 0)– 2 is not PC (1–2 is an edge of
-- colour 0 only, 0–1 of colour 0 only).
example : ¬ IsKPC G1 [0, 1, 2] := by decide

section Checks

variable {k n : ℕ}

/-- Check helper: all COLOURED PC paths from the current path to `t` (each path with each of its
valid colourings separately, as `verify_gadget.py` counts them): pairs (vertex list, colour list),
both from the start. `T` is the colour table `colTab H`, `last` the colour of the step before. -/
def cpaths (T : Array (Array (List (Fin k)))) (t : Fin n) :
    ℕ → List (Fin n) → List (Fin k) → Fin n → Option (Fin k) → List (List (Fin n) × List (Fin k))
  | 0, vis, cs, x, _ => if x = t then [(vis.reverse, cs.reverse)] else []
  | f + 1, vis, cs, x, last =>
    if x = t then [(vis.reverse, cs.reverse)] else
    (List.finRange n).flatMap fun w =>
      if w ∈ vis then [] else
        ((T[x.val]!)[w.val]!).flatMap fun c =>
          if last = some c then [] else cpaths T t f (w :: vis) (c :: cs) w (some c)

/-- Check helper: the coloured PC paths of `H` from `u` to `v`. -/
def cpathsUV (H : Fin k → Equiv.Perm (Fin n)) (u v : Fin n) : List (List (Fin n) × List (Fin k)) :=
  cpaths (colTab H) v n [u] [] u none

end Checks

-- The enumerator agrees with the definition: on every triple on `Fin 4` with first path the
-- identity and all `u ≠ v`, its vertex lists are exactly the lists `l` with `IsUVPC H u v l`
-- (all lists of length ≤ 4 enumerated from the definition).
#eval decide (∀ s t : Equiv.Perm (Fin 4), let H : Fin 3 → Equiv.Perm (Fin 4) := ![1, s, t]
  ∀ u v : Fin 4, u ≠ v →
    ((cpathsUV H u v).map Prod.fst).toFinset =
      ((Finset.range 5).biUnion fun m => if m ≤ 4 then
        ((Finset.univ : Finset (Fin m → Fin 4)).image List.ofFn).filter (IsUVPC H u v) else ∅))
-- true

-- Fact G (data): the coloured PC paths of G₁ from 0 to 8, counted as in `verify_gadget.py`:
-- (total, neither X nor Y, X only, Y only, both) = (374, 158, 92, 124, 0) (corpus R1.6 and the p2
-- audit: 374 = 158 + 92 + 124 + 0); every vertex list satisfies `IsUVPC G1 0 8`; the distinct
-- vertex lists, and how many of them use both edges (0).
#eval
  let P := cpathsUV G1 0 8
  let X := fun (l : List (Fin 11)) => decide (UsesEdge l 2 9)
  let Y := fun (l : List (Fin 11)) => decide (UsesEdge l 5 10)
  (P.length, (P.filter fun x => !X x.1 && !Y x.1).length, (P.filter fun x => X x.1 && !Y x.1).length,
    (P.filter fun x => !X x.1 && Y x.1).length, (P.filter fun x => X x.1 && Y x.1).length,
    P.all fun x => decide (IsUVPC G1 0 8 x.1),
    (P.map Prod.fst).dedup.length, ((P.map Prod.fst).dedup.filter fun l => X l && Y l).length)
-- (374, 158, 92, 124, 0, true, 72, 0)

-- c(G₁) = 11 and ρ(G₁) = 11 (𝒪₁ = G₁: N₁ = 11, bounds c ≤ 11, ρ ≤ 13).
#eval (crossDfs G1 0 8, rhoDfs G1)
-- (11, 11)

-- 𝒪₀: one tripled edge on `Fin 2` (all three colours the same path 0, 1): c = ρ = 2 = the bounds.
#eval (rhoK (fun _ => 1 : Fin 3 → Equiv.Perm (Fin 2)), crossDef (fun _ => 1 : Fin 3 → Equiv.Perm (Fin 2)) 0 1)
-- (2, 2)

/-- Check data: the tower 𝒪₂ on `N₂ = 29` vertices (`_scratch/R1-k3/tower_d2.txt`, the output of
`tower.py 2`, relabelled so that colour 0 is 0, 1, …, 28; u = 0, v = 28). -/
def O2orders : List (List ℕ) :=
  [List.range 29,
   [0, 14, 25, 24, 23, 17, 18, 16, 19, 21, 22, 20, 15, 13, 1, 12, 11, 10, 4, 5, 3, 6, 8, 9, 7, 2, 26,
    27, 28],
   [0, 27, 2, 11, 4, 5, 3, 6, 7, 8, 9, 10, 12, 1, 13, 14, 15, 24, 17, 18, 16, 19, 20, 21, 22, 23, 25,
    26, 28]]

def O2 : Fin 3 → Equiv.Perm (Fin 29) := fun i => (toPerm? 29 (O2orders.getD i.val [])).getD 1

-- The orders are Hamiltonian paths of `Fin 29` from 0 to 28; the crossing number of 𝒪₂ is 19
-- (corpus R1.6: c(𝒪₂) = 19 against the bound 9·2 + 2 = 20).
#eval (O2orders.all fun o => (toPerm? 29 o).isSome && o.head? == some 0 && o.getLast? == some 28,
  crossDfs O2 0 28)
-- (true, 19)

-- The log-free form of (POLYLOG) against the floating-point form `ρ ≤ 18 (log₂ n)²`.
-- For a fixed `q ≥ 1` the constraint `∀ p, n^q < 2^p → ρ q² ≤ 18 p²` is tightest at the least such
-- `p`, which is `Nat.log2 (n^q) + 1`; so the log-free form restricted to `1 ≤ q ≤ Q` is
-- `∀ q ≤ Q, ρ q² ≤ 18 (Nat.log2 (n^q) + 1)²` (exact in `p`, finite in `q`: it can only err
-- towards "true", near `ρ = 18 (log₂ n)²`). With `Q = 400`, for `2 ≤ n ≤ 40` and `ρ ≤ 300`, the
-- list of (n, ρ) where the two forms disagree:
#eval
  let Q := 400
  ((List.range 39).flatMap fun n' =>
    let n := n' + 2
    let tight := (List.range Q).map fun q' => (q' + 1, Nat.log2 (n ^ (q' + 1)) + 1)
    (List.range 301).filterMap fun ρ =>
      let fl := decide (ρ.toFloat ≤ 18 * (Float.log2 n.toFloat) ^ 2)
      let nat := tight.all fun (q, p) => decide (ρ * q ^ 2 ≤ 18 * p ^ 2)
      if fl == nat then none else some (n, ρ))
-- []
-- and the least `p` with `n^q < 2^p` is `Nat.log2 (n^q) + 1` (small range).
#eval (List.range 30).all fun n' => (List.range 12).all fun q' => (List.range 80).all fun p =>
  let n := n' + 2; let q := q' + 1
  decide (n ^ q < 2 ^ p ↔ Nat.log2 (n ^ q) + 1 ≤ p)
-- true

end RhoMinK
