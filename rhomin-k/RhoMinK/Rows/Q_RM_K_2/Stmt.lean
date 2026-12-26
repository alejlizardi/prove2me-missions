/-
# Q-RM-K.2 — Theorem DET: a linear upper bound with constant < 1 (fidelity set: statement only)

Ledger row (rhomin, Q-RM-K.2, written proof `RM-K/FINDINGS.md#R1.3`):
  claim: Theorem DET: for every k >= 2 and n >= 1,
    rho_min^{(k)}(n) <= n - floor((n-1)/(3k-1)) + 2
    (chain of detour gadgets W(k) on 3k vertices, each of whose PC paths between the common ends
    misses a vertex). In particular rho_min^{(k)}(n) is not n - O(1) for any fixed k.
  scope: all k >= 2, all n >= 1.

Reading (definitions in `RhoMinK.Defs.Basic`: `rhoMinK k n` is ρ_min^{(k)}(n), the minimum over
all k-tuples of Hamiltonian paths on `Fin n` of the largest number of vertices of a PC path).
* The bound is stated without subtraction: `rhoMinK k n + (n - 1) / (3 * k - 1) ≤ n + 2`. Here
  `/` is natural division, i.e. the floor of the claim. Since `3k - 1 ≥ 5`, `⌊(n-1)/(3k-1)⌋ ≤ n`,
  so `n - ⌊(n-1)/(3k-1)⌋ + 2` has no truncation and the two forms are equivalent (checked below on a
  range by `#eval`). `n - 1` and `3 * k - 1` are exact for `n ≥ 1`, `k ≥ 2`.
* "In particular ρ_min^{(k)}(n) is not n − O(1) for any fixed k" is stated as its own conjunct:
  for every `k ≥ 2` and every constant `C` there is `n ≥ 1` with `ρ_min^{(k)}(n) + C < n`. (Since
  `ρ_min^{(k)}(n) ≤ n`, "n − O(1)" means `n ≤ ρ_min^{(k)}(n) + C` for all `n`; this is its negation.)
* The parenthesis (the chain of detour gadgets, Lemma D1, Lemma D2) names the method of the written
  proof; it is not part of the statement. The gadget and the chain appear below only as check data.

Axioms: none. The written proof (R1.3: D1, D2, DET) cites no row; it is self-contained.

Below the statement: small-case checks of the definitions against the program's data (no proof of
the statement, no `sorry`).
-/
import RhoMinK.Defs.Basic
import RhoMinK.Rows.Q_RM_K_4.Stmt
import Mathlib.Data.Fin.VecNotation

namespace RhoMinK

/-- **Q-RM-K.2 (Theorem DET).** For every `k ≥ 2` and `n ≥ 1`:
`ρ_min^{(k)}(n) ≤ n − ⌊(n − 1)/(3k − 1)⌋ + 2`, written as
`ρ_min^{(k)}(n) + ⌊(n − 1)/(3k − 1)⌋ ≤ n + 2`; and in particular, for every `k ≥ 2`,
ρ_min^{(k)}(n) is not `n − O(1)`: for every `C` some `n ≥ 1` has `ρ_min^{(k)}(n) + C < n`. -/
def Stmt_Q_RM_K_2 : Prop :=
  (∀ k n : ℕ, 2 ≤ k → 1 ≤ n → rhoMinK k n + (n - 1) / (3 * k - 1) ≤ n + 2) ∧
  (∀ k : ℕ, 2 ≤ k → ∀ C : ℕ, ∃ n : ℕ, 1 ≤ n ∧ rhoMinK k n + C < n)

/-! ## Small-case checks (not part of the statement) -/

-- The subtraction-free form is the claim's form `ρ ≤ n - ⌊(n-1)/(3k-1)⌋ + 2` (all `ρ ≤ n + 3`,
-- `n ≤ 60`, `k ≤ 6`), and `n - ⌊(n-1)/(3k-1)⌋` never truncates there.
#eval (List.range 5).all fun k' => (List.range 60).all fun n' => (List.range (n' + 5)).all fun ρ =>
    let k := k' + 2; let n := n' + 1
    decide ((ρ + (n - 1) / (3 * k - 1) ≤ n + 2 ↔ ρ ≤ n - (n - 1) / (3 * k - 1) + 2) ∧
      (n - 1) / (3 * k - 1) < n)
-- true

section Checks

/-- Check helper: the permutation "vertex ↦ position" of the Hamiltonian path visiting the
entries of `o` in order, if `o` lists every vertex of `Fin n` exactly once (else `none`). -/
def toPerm? (n : ℕ) (o : List ℕ) : Option (Equiv.Perm (Fin n)) :=
  if hn : 0 < n then
    let pos : Fin n → Fin n := fun v => ⟨o.idxOf v.val % n, Nat.mod_lt _ hn⟩
    let ord : Fin n → Fin n := fun j => ⟨o.getD j.val 0 % n, Nat.mod_lt _ hn⟩
    if h : o.length = n ∧ (∀ x ∈ o, x < n) ∧ (∀ x, ord (pos x) = x) ∧ (∀ x, pos (ord x) = x) then
      some ⟨pos, ord, h.2.2.1, h.2.2.2⟩
    else none
  else none

/-- Check helper: the number of vertices of the chain `C(k, K; r)` of R1.3: `K(3k − 1) + 1 + r`. -/
abbrev chainN (k K r : ℕ) : ℕ := K * (3 * k - 1) + r + 1

/-- Check helper: the order of colour `i` (0-based; the corpus's colour `i + 1`, gap
`g = 3i`) on the chain `C(k, K; r)` of R1.3. Labels, with `L = 3k − 2`: backbone vertex `b_t`
of copy `j` (0-based) is `j·L + t` (so `v` of copy `j` is `u` of copy `j + 1`), the cut vertices
are `0, L, …, K·L`; the tail is `K·L + 1, …, K·L + r`; the detour vertex of copy `j` is
`K·L + r + 1 + j`. Colour `i` runs along the backbone, passing through the detour vertex of
each copy between `b_{3i}` and `b_{3i+1}`, then along the tail. -/
def chainOrder (k K r i : ℕ) : List ℕ :=
  let L := 3 * k - 2
  ((List.range K).flatMap fun j => (List.range L).flatMap fun t =>
      if t = 3 * i then [j * L + t, K * L + r + 1 + j] else [j * L + t]) ++
    [K * L] ++ (List.range r).map fun s => K * L + 1 + s

/-- Check helper: the chain `C(k, K; r)` as a `k`-tuple of Hamiltonian paths (`1` if an order
failed to be a permutation; `chainOk` checks that none does). -/
def chainH (k K r : ℕ) : Fin k → Equiv.Perm (Fin (chainN k K r)) :=
  fun i => (toPerm? (chainN k K r) (chainOrder k K r i.val)).getD 1

def chainOk (k K r : ℕ) : Bool :=
  (List.range k).all fun i => (toPerm? (chainN k K r) (chainOrder k K r i)).isSome

variable {k n : ℕ}

/-- Check helper: the table of edge colours, entry `v`, `w` = the colours `c` with `KAdj H c v w`
(computed once from the positions on each path, so the searches below do not re-evaluate `H`). -/
def colTab (H : Fin k → Equiv.Perm (Fin n)) : Array (Array (List (Fin k))) :=
  let P : List (Fin k × Array ℕ) :=
    (List.finRange k).map fun i => let p := H i; (i, Array.ofFn fun v : Fin n => (p v).val)
  Array.ofFn fun v : Fin n => Array.ofFn fun w : Fin n =>
    P.filterMap fun x => if x.2[v]! + 1 = x.2[w]! ∨ x.2[w]! + 1 = x.2[v]! then some x.1 else none

/-- Check helper: the colours `c'` that the step `v w` can take after a path whose possible last
colours are `S` (`none` = no step before): `v w` is an edge of colour `c'` and some colour of `S`
differs from `c'`. (The path is PC iff this set stays non-empty: `KAlt` asks for one colouring.) -/
def nextCols (T : Array (Array (List (Fin k)))) (S : Option (List (Fin k))) (v w : Fin n) :
    List (Fin k) :=
  (T[v.val]!)[w.val]!.filter fun c' =>
    match S with
    | none => true
    | some S => S.any fun c => decide (c ≠ c')

/-- Check helper: depth-first search, the largest number of vertices of a PC path that extends
the path `vis` (current vertex `v`, `S` the possible colours of the step into it). -/
def dfsLong (T : Array (Array (List (Fin k)))) :
    ℕ → List (Fin n) → Fin n → Option (List (Fin k)) → ℕ
  | 0, vis, _, _ => vis.length
  | f + 1, vis, v, S =>
    (List.finRange n).foldl (fun acc w =>
      if w ∈ vis then acc else
        let S' := nextCols T S v w
        if S'.isEmpty then acc else max acc (dfsLong T f (w :: vis) w (some S'))) vis.length

/-- Check helper: ρ(H) by depth-first search (compared with `rhoK` below before use). -/
def rhoDfs (H : Fin k → Equiv.Perm (Fin n)) : ℕ :=
  let T := colTab H
  (List.finRange n).foldl (fun acc v => max acc (dfsLong T n [v] v none)) 0

/-- Check helper: the largest number of vertices of a PC path from the current path `vis` to `t`
(`0` if there is none). -/
def dfsTo (T : Array (Array (List (Fin k)))) (t : Fin n) :
    ℕ → List (Fin n) → Fin n → Option (List (Fin k)) → ℕ
  | 0, vis, v, _ => if v = t then vis.length else 0
  | f + 1, vis, v, S =>
    if v = t then vis.length else
    (List.finRange n).foldl (fun acc w =>
      if w ∈ vis then acc else
        let S' := nextCols T S v w
        if S'.isEmpty then acc else max acc (dfsTo T t f (w :: vis) w (some S'))) 0

/-- Check helper: the crossing number `c(W)`: the largest number of vertices of a PC path from
`u` to `v` (`0` if none). -/
def crossDfs (H : Fin k → Equiv.Perm (Fin n)) (u v : Fin n) : ℕ := dfsTo (colTab H) v n [u] u none

/-- Check helper, straight from the definition: the largest `m ≤ n` such that some PC path with
`m` vertices runs from `u` to `v` (`0` if none). -/
def crossDef (H : Fin k → Equiv.Perm (Fin n)) (u v : Fin n) : ℕ :=
  Nat.findGreatest (fun m => ∃ f : Fin m → Fin n, IsKPC H (List.ofFn f) ∧
    (List.ofFn f).head? = some u ∧ (List.ofFn f).getLast? = some v) n

end Checks

-- The chain orders are Hamiltonian paths (all `k ≤ 5`, `K ≤ 4`, `r ≤ 5`).
#eval (List.range 4).all fun k' => (List.range 5).all fun K => (List.range 6).all fun r =>
  chainOk (k' + 2) K r
-- true

-- The gadget `W(3) = C(3, 1; 0)` is the pinned check datum `Wk3` of Q-RM-K.4 (backbone 0..7,
-- detour vertex 8 in the gaps 0, 3, 6).
example : chainH 3 1 0 = Wk3 := by decide

-- `W(2) = C(2, 1; 0)` (6 vertices): backbone 0..4, detour vertex 5 in the gaps 0 and 3.
#eval ((List.range 2).map fun i => chainOrder 2 1 0 i)
-- [[0, 5, 1, 2, 3, 4], [0, 1, 2, 3, 5, 4]]

-- The DFS agrees with the definition: `rhoDfs = rhoK` and `crossDfs = crossDef` (all end pairs)
-- for every triple on `Fin 4` with first path the identity, and on W(2) (6 vertices);
-- `rhoK (W(2)) = 6`: W(2) has a PC Hamiltonian path, but not between its ends (crossing 5).
#eval decide (∀ s t : Equiv.Perm (Fin 4), let H : Fin 3 → Equiv.Perm (Fin 4) := ![1, s, t]
  rhoDfs H = rhoK H ∧ ∀ u v : Fin 4, crossDfs H u v = crossDef H u v)
-- true
#eval (rhoK (chainH 2 1 0), rhoDfs (chainH 2 1 0), crossDef (chainH 2 1 0) 0 4,
  crossDfs (chainH 2 1 0) 0 4)
-- (6, 6, 5, 5)
example : IsKPC (chainH 2 1 0) [0, 5, 4, 3, 2, 1] := by decide

-- Lemma D1 (data): the crossing number of `W(k)` between its ends `u = 0`, `v = L = 3k − 2` is
-- `3k − 1 = |W(k)| − 1`, while `ρ(W(k)) = 3k` (k = 2, 3, 4).
#eval (crossDfs (chainH 2 1 0) 0 4, rhoDfs (chainH 2 1 0),
  crossDfs (chainH 3 1 0) 0 7, rhoDfs (chainH 3 1 0),
  crossDfs (chainH 4 1 0) 0 10, rhoDfs (chainH 4 1 0))
-- (5, 6, 8, 9, 11, 12)

-- Theorem DET on the chains (data): `ρ(C(k, K; r))` against the bound `n − K + 2`
-- (`n = K(3k − 1) + 1 + r`, `K = ⌊(n − 1)/(3k − 1)⌋`), as triples (n, ρ, bound); `ρ ≤ bound`
-- throughout, with equality at `r = 0` (k = 2: K = 1..5; k = 3: K = 1..3; r = 0, 1). These bound
-- ρ_min^{(k)}(n) from above only through the definition `rhoMinK = min`; nothing is claimed here
-- about ρ_min itself.
#eval (List.range 5).map fun K => (List.range 2).map fun r =>
  let n := chainN 2 (K + 1) r
  (n, rhoDfs (chainH 2 (K + 1) r), n - (n - 1) / 5 + 2)
-- [[(6, 6, 7), (7, 7, 8)], [(11, 11, 11), (12, 11, 12)], [(16, 15, 15), (17, 15, 16)],
--  [(21, 19, 19), (22, 19, 20)], [(26, 23, 23), (27, 23, 24)]]
#eval (List.range 3).map fun K => (List.range 2).map fun r =>
  let n := chainN 3 (K + 1) r
  (n, rhoDfs (chainH 3 (K + 1) r), n - (n - 1) / 8 + 2)
-- [[(9, 9, 10), (10, 10, 11)], [(17, 17, 17), (18, 17, 18)], [(25, 24, 24), (26, 24, 25)]]

end RhoMinK
