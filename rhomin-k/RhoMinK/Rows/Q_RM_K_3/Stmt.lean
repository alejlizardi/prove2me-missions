/-
# Q-RM-K.3 — the Through Lemma (fidelity set: statement only)

Ledger row (rhomin, Q-RM-K.3, written proof `RM-K/FINDINGS.md#R1.4`; claim as corrected by the p2
gate w-409 on 2026-12-11):
  claim: Through Lemma: for three Hamiltonian paths H_1,H_2,H_3 on a finite set D, |D| >= 2:
    (ABS) if x,y are the ends of H_1 there is a PC path from x to y whose first and last edges are
    not of colour 1; (JUMP) if p is an end of H_a, q an end of H_b, a != b, p != q, there is a PC
    path from p to q whose first edge is not of colour a and whose last edge is not of colour b.
    Corollary: if D (|D| >= 2) is a common interval of three Hamiltonian paths of a larger set,
    call a port a pair (p,i) with p an end of H_i restricted to D; then for any two ports (p,i),
    (q,j) with p != q there is a PC path inside D from p to q whose first edge is not of colour i
    and whose last edge is not of colour j (for p = q, i != j, the single vertex serves); so a PC
    path entering D at p by colour i can cross D and leave at q by colour j.
  scope: any three Hamiltonian paths on any finite set (hence any k >= 3 colours); false for k = 2.

Reading (definitions in `RhoMinK.Defs.Basic` and `RhoMinK.Defs.Ports`).
* The scope's "any k ≥ 3 colours" is stated: `H : Fin k → Equiv.Perm (Fin n)` with `3 ≤ k`; the
  three-path claim is the case `k = 3`. With more colours a PC path may use every colour, and in
  the Corollary `D` is a common interval of all `k` paths.
* (ABS) is stated for every colour `i` (the claim's "colour 1" is a label; colours are
  interchangeable), with `x ≠ y` ("the ends" = the two ends; `n ≥ 2`).
* "A PC path from p to q whose first edge is not of colour a and whose last edge is not of colour
  b" is `CrossPath H D p a q b l`: ONE colouring of the steps of `l` meets the PC condition and both
  end conditions. In (ABS), (JUMP) the set is all of `Fin n` (`D = univ`).
* Corollary: the "larger set" is `Fin n`, the block is `D : Finset (Fin n)` with `2 ≤ |D|` and
  `IsInterval H D`; ports are `IsPort H D i p`. The case `p = q`, `i ≠ j` is included (`p ≠ q ∨
  i ≠ j`); there `[p]` is meant to serve, and `CrossPath H D p i p j [p]` holds iff `i ≠ j`. The
  closing "so a PC path entering D at p by colour i can cross D and leave at q by colour j" is
  stated for the same path `l`: for any `α, β ∉ D`, `α ≠ β`, with `α –i– p` and `q –j– β` edges
  of the stated colours, `α :: l ++ [β]` is a PC path of the whole graph.
* Not claimed and not stated: any length of the path; anything for `k = 2` (there the claim is
  false: a check below exhibits a two-colour instance violating (ABS)).

Axioms: none. The input of the written proof, NGT-D25 = Q-RM-BS.1 (Lemma R), is proved in
`prove2me-missions` as `RhoMin.reach` (library `RhoMinLean`) and will be imported as a theorem in
the proof, not assumed.

Below the statement: small-case checks of the definitions against the program's data (no proof of
the statement, no `sorry`).
-/
import RhoMinK.Defs.Basic
import RhoMinK.Defs.Ports
import RhoMinK.Rows.Q_RM_K_4.Stmt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Option

namespace RhoMinK

/-- **Q-RM-K.3 (Through Lemma).** For every `k ≥ 3` and every `k`-tuple `H` of Hamiltonian paths
on `Fin n`:
* (ABS) if `n ≥ 2` and `x ≠ y` are the two ends of `H i`, there is a PC path from `x` to `y` whose
  first and last edges are not of colour `i`;
* (JUMP) if `n ≥ 2`, `a ≠ b`, `p` is an end of `H a`, `q` an end of `H b`, `p ≠ q`, there is a PC
  path from `p` to `q` whose first edge is not of colour `a` and whose last edge is not of colour
  `b`;
* (Corollary) if `D` is a common interval of the paths with `|D| ≥ 2`, then for any two ports
  `(p, i)`, `(q, j)` of `D` with `p ≠ q` or `i ≠ j` there is a PC path `l` inside `D` from `p` to
  `q`, first edge not of colour `i`, last edge not of colour `j`; and `l` extended by an edge
  `α –i– p` before it and an edge `q –j– β` after it (`α ≠ β` outside `D`) is a PC path. -/
def Stmt_Q_RM_K_3 : Prop :=
  ∀ k n : ℕ, 3 ≤ k → ∀ H : Fin k → Equiv.Perm (Fin n),
    -- (ABS)
    (2 ≤ n → ∀ (i : Fin k) (x y : Fin n), IsEnd H i x → IsEnd H i y → x ≠ y →
      ∃ l : List (Fin n), CrossPath H Finset.univ x i y i l) ∧
    -- (JUMP)
    (2 ≤ n → ∀ (a b : Fin k) (p q : Fin n), a ≠ b → IsEnd H a p → IsEnd H b q → p ≠ q →
      ∃ l : List (Fin n), CrossPath H Finset.univ p a q b l) ∧
    -- (Corollary: crossing a common interval between any two ports)
    (∀ D : Finset (Fin n), 2 ≤ D.card → IsInterval H D →
      ∀ (p : Fin n) (i : Fin k) (q : Fin n) (j : Fin k),
        IsPort H D i p → IsPort H D j q → (p ≠ q ∨ i ≠ j) →
        ∃ l : List (Fin n), CrossPath H D p i q j l ∧
          ∀ α β : Fin n, α ∉ D → β ∉ D → α ≠ β → KAdj H i α p → KAdj H j q β →
            IsKPC H (α :: l ++ [β]))

/-! ## Small-case checks (not part of the statement) -/

section Checks

variable {k n : ℕ}

/-- Check helper, straight from the definition: is there `l` with `CrossPath H D p i q j l`?
(a PC path has at most `n` vertices, so lists of length `≤ n` suffice). -/
def hasCrossDef (H : Fin k → Equiv.Perm (Fin n)) (D : Finset (Fin n)) (p : Fin n) (i : Fin k)
    (q : Fin n) (j : Fin k) : Bool :=
  (List.range (n + 1)).any fun m => decide (∃ f : Fin m → Fin n, CrossPath H D p i q j (List.ofFn f))

/-- Check helper: depth-first search for a crossing path (a separate program; compared with
`hasCrossDef` below before it is used at larger `n`). State: visited vertices, current vertex,
colour of the step into it. -/
def dfsCross (H : Fin k → Equiv.Perm (Fin n)) (D : Finset (Fin n)) (q : Fin n) (j : Fin k) :
    ℕ → List (Fin n) → Fin n → Option (Fin k) → Bool
  | 0, _, v, c => decide (v = q ∧ KCross H c [v] (some j))
  | f + 1, vis, v, c =>
    if v = q then decide (KCross H c [v] (some j)) else
      (List.finRange n).any fun w => decide (w ∈ D ∧ w ∉ vis) &&
        (List.finRange k).any fun c' => decide (c ≠ some c' ∧ KAdj H c' v w) &&
          dfsCross H D q j f (w :: vis) w (some c')

def hasCrossDfs (H : Fin k → Equiv.Perm (Fin n)) (D : Finset (Fin n)) (p : Fin n) (i : Fin k)
    (q : Fin n) (j : Fin k) : Bool :=
  decide (p ∈ D) && dfsCross H D q j n [p] p (some i)

/-- Check helper: the ports of `D`. -/
def ports (H : Fin k → Equiv.Perm (Fin n)) (D : Finset (Fin n)) : List (Fin n × Fin k) :=
  ((List.finRange n).flatMap fun p => (List.finRange k).map fun i => (p, i)).filter
    fun x => decide (IsPort H D x.2 x.1)

/-- Check helper: the Corollary's existence part for all port pairs of `D` (with a given finder). -/
def allPortPairs (find : Fin n → Fin k → Fin n → Fin k → Bool) (P : List (Fin n × Fin k)) : Bool :=
  P.all fun x => P.all fun y => (x.1 = y.1 && x.2 = y.2) || find x.1 x.2 y.1 y.2

/-- Check helper: (ABS) and (JUMP) for `H` (all end pairs), with a given finder on `univ`. -/
def absJump (H : Fin k → Equiv.Perm (Fin n))
    (find : Fin n → Fin k → Fin n → Fin k → Bool) : Bool :=
  (List.finRange k).all fun a => (List.finRange k).all fun b =>
    (List.finRange n).all fun p => (List.finRange n).all fun q =>
      !(decide (IsEnd H a p ∧ IsEnd H b q ∧ p ≠ q)) || find p a q b

/-- Check helper: `P` holds for all triples of Hamiltonian paths on `Fin n` with the first one the
identity (relabelling the vertices by their positions on path 0 loses nothing). -/
def allTriples (n : ℕ) (P : (Fin 3 → Equiv.Perm (Fin n)) → Bool) : Bool :=
  decide (∀ s t : Equiv.Perm (Fin n), P ![1, s, t] = true)

end Checks

-- `KCross` with no edge after the path is `KAlt` (all lists of ≤ 4 vertices on `Fin 4`, all start
-- states, for two triples).
#eval [(![1, 1, 1] : Fin 3 → Equiv.Perm (Fin 4)),
    ![1, Equiv.swap 0 2, Equiv.swap 1 3 * Equiv.swap 0 1]].all fun H =>
  (List.range 5).all fun m => decide (∀ (p : Option (Fin 3)) (f : Fin m → Fin 4),
    KCross H p (List.ofFn f) none ↔ KAlt H p (List.ofFn f))
-- true

-- A single vertex can be entered by colour `i` and left by colour `j` iff `i ≠ j`.
#eval decide (∀ (H : Fin 3 → Equiv.Perm (Fin 2)) (v : Fin 2) (i j : Fin 3),
    KCross H (some i) [v] (some j) ↔ i ≠ j)
-- true

-- On the whole set, the ports are exactly the ends of the paths, and `univ` is a common interval
-- (all triples on `Fin 3`).
#eval decide (∀ H : Fin 3 → Equiv.Perm (Fin 3), IsInterval H Finset.univ ∧
    ∀ i p, IsPort H Finset.univ i p ↔ IsEnd H i p)
-- true

-- (ABS) and (JUMP) hold for every triple on `Fin 2` and `Fin 3` (definition-based finder).
#eval allTriples 2 (fun H => absJump H (hasCrossDef H Finset.univ)) &&
  allTriples 3 (fun H => absJump H (hasCrossDef H Finset.univ))
-- true

-- The DFS finder agrees with the definition on every port pair of every triple on `Fin 3` and of
-- the triples on `Fin 4` with second path the identity.
#eval (allTriples 3 fun H => (List.finRange 3).all fun p => (List.finRange 3).all fun i =>
    (List.finRange 3).all fun q => (List.finRange 3).all fun j =>
      hasCrossDef H Finset.univ p i q j == hasCrossDfs H Finset.univ p i q j) &&
  decide (∀ t : Equiv.Perm (Fin 4), let H : Fin 3 → Equiv.Perm (Fin 4) := ![1, 1, t]
    ((List.finRange 4).all fun p => (List.finRange 3).all fun i =>
    (List.finRange 4).all fun q => (List.finRange 3).all fun j =>
      hasCrossDef H Finset.univ p i q j == hasCrossDfs H Finset.univ p i q j) = true)
-- true

-- (ABS) and (JUMP) hold for every triple on `Fin 4` and `Fin 5` with first path the identity
-- (DFS finder). Corpus: `lemma_check.cpp`, all triples on 2..7 vertices.
#eval allTriples 4 (fun H => absJump H (hasCrossDfs H Finset.univ)) &&
  allTriples 5 (fun H => absJump H (hasCrossDfs H Finset.univ))
-- true

-- `false for k = 2`: with two colours, both paths `0, 1, 2`, (ABS) fails for colour 0 and the ends
-- 0, 2 (the only PC path from 0 to 2 is 0 –1– 1 –0– 2, whose last edge has colour 0).
example : ¬ ∃ m : Fin 4, ∃ f : Fin m → Fin 3,
    CrossPath (![1, 1] : Fin 2 → Equiv.Perm (Fin 3)) Finset.univ 0 0 2 0 (List.ofFn f) := by
  decide
example : IsEnd (![1, 1] : Fin 2 → Equiv.Perm (Fin 3)) 0 0 ∧
    IsEnd (![1, 1] : Fin 2 → Equiv.Perm (Fin 3)) 0 2 := by decide

-- The detour gadget W(3) of RM-K R1.3 (`Wk3`, 9 vertices, ends 0 and 7 of every colour): (ABS)
-- and (JUMP) hold, although every PC path from 0 to 7 misses a vertex (Lemma D1).
#eval (absJump Wk3 (hasCrossDfs Wk3 Finset.univ),
  (ports Wk3 Finset.univ).map fun x => (x.1.val, x.2.val))
-- (true, [(0, 0), (0, 1), (0, 2), (7, 0), (7, 1), (7, 2)])

-- A common interval inside the ρ_min^{(3)}(11) witness `W11` of R1.2: D = {2, …, 8}
-- (H₁ = id, H₂ = 0,1,2,3,4,6,7,8,5,9,10, H₃ = 0,1,5,2,3,4,6,7,8,9,10). Its ports are (2,0), (8,0),
-- (2,1), (5,1), (5,2), (8,2), and every port pair is joined inside D; {5, 6, 7, 8} is not a common
-- interval (5 sits at position 2 on H₃).
def D11 : Finset (Fin 11) := {2, 3, 4, 5, 6, 7, 8}

example : IsInterval W11 D11 ∧ ¬ IsInterval W11 {5, 6, 7, 8} := by decide

#eval ((ports W11 D11).map fun x => (x.1.val, x.2.val),
  allPortPairs (hasCrossDfs W11 D11) (ports W11 D11))
-- ([(2, 0), (2, 1), (5, 1), (5, 2), (8, 0), (8, 2)], true)

-- The two parts of the Corollary on one port pair: from (2, 0) to (8, 2) the path 2 –2– 5 –1– 8
-- stays in D; entered by the colour-0 edge 1 –0– 2 and left by the colour-2 edge 8 –2– 9 it is a
-- PC path of the whole graph. The same path does not serve for leaving by colour 1 (its last edge
-- 5 – 8 carries colour 1 only).
example : CrossPath W11 D11 2 0 8 2 [2, 5, 8] ∧ IsKPC W11 [1, 2, 5, 8, 9] := by decide
example : ¬ CrossPath W11 D11 2 0 8 1 [2, 5, 8] := by decide

end RhoMinK
