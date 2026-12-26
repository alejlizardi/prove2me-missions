/-
# Q-RM-K.8 — Theorem ALL-K: door gadgets D_k and ρ_min^{(k)}(n) ≤ (12·2^k − 4) log₂ n for every k ≥ 3
# (fidelity set: statement only)

Ledger row (rhomin, Q-RM-K.8, written proof `RM-K/FINDINGS.md#R2.9`; claim as corrected by the p2
gate w-429 on 2026-12-11):
  claim: Theorem ALL-K: for every k >= 3 and every n >= 2, rho_min^{(k)}(n) <= (12*2^k - 4) log2 n;
    with NGT-L1, rho_min^{(k)}(n) = Theta(log n) for every fixed k >= 3. Construction: door gadgets
    D_k (k colours, 2^k + 1 vertices) defined by D_2 = (H1 = u,x0,x1,t,v; H2 = u,t,x0,x1,v) and
    D_{k+1} = Phi(D_k), where Phi(D) has colours 1..k forming D[D' . E] (the slot of an outer copy
    holds an inner copy D' in series with one new vertex s) and a new door colour 0 with path
    u, x0', x1', R', v', u', s, R, v (the door path of D[D' . E] with the inner terminal u' moved
    behind v'). Proposition PHI: Phi preserves (G1) slot consecutive in the same order in all paths,
    (G2) the door path begins u,x0,x1 and the door {u,x0} has one colour, (G3) in G(D) with the door
    colour doubled on every edge of the door path except the door, every PC u-v path through the
    slot edge begins u,x0,x1. Then with g = 2^k+1 and N(B1,B2) = D_k[B1 . D_k[B2]], for every member
    of height h: c' <= g, crossing number c <= 4g-5, L <= (6g-8)h+2, rho <= max(2, (12g-16)h-g+4).
  scope: every fixed k >= 3, all n >= 2; proof in FINDINGS R2.9 using Lemmas INT, SER and the proofs
    of Lemmas DOOR, NEST of R2.2 read with g = 2^k+1 (DOOR_k, NEST_k); for k = 3 it gives 92 log2 n
    again through D_3 = Phi(D_2); the closed form of D_k printed in R2.9 is compared with Phi by a
    program for k <= 7 and is not part of the claim; machine checks: [...]; the constant 12*2^k is
    not claimed to be of the right order in k.

Reading (definitions in `RhoMinK.Defs.Basic` for ρ_min^{(k)} and `RhoMinK.Defs.Door` for blocks,
door gadgets, Φ, D_k, series, substitution and 𝒯_k; see the header of `Defs/Door.lean` for the
encoding: a k-block is a list of k visiting orders of `0, …, size − 1`, terminals `0` and
`size − 1`, door colour `0`). The statement is the conjunction of five sentences, one for each
assertion of the claim:
* (PHI) Proposition PHI: for every door gadget D (strong form (G1)–(G3), k ≥ 2 colours, numbered
  along its door path), Φ(D) is a door gadget with k + 1 colours (door colour 0, numbered along its
  own door path u, x₀′, x₁′, R′, v′, u′, s, R°, v) and |Φ(D)| = 2|D| − 1. The numbering along the
  door path is a choice of names only: every gadget is renamed to exactly one numbered gadget, and
  (G1)–(G3) and Φ are invariant under renaming. Stated for all D, as R2.9 proves it (not only for
  D_k).
* (D_k) for every k ≥ 2, D_k (`doorK k`: D₂, then Φ) is a door gadget with k colours on 2^k + 1
  vertices.
* (T_k) Proposition T_k: for every k ≥ 3, with g = 2^k + 1, every member B of 𝒯_k (generated from
  E by N(B₁, B₂) = D_k[B₁ · D_k[B₂]]) of height h is a k-block with c′(B) ≤ g, c(B) ≤ 4g − 5,
  L(B) ≤ (6g − 8)h + 2 and ρ(B) ≤ max(2, (12g − 16)h − g + 4). In ℕ the last bound is written
  `max 2 ((12g − 16)h + 4 − g)`: for h ≥ 1 the subtraction is exact ((12g − 16)h ≥ 11g − 16 ≥ g);
  for h = 0 the integer value 4 − g is negative and the natural one is 0, so both sides give 2.
  "Is a k-block" (`IsBlock B`) is implicit in "member" and is stated so that the bounds are about a
  genuine block.
* (ALL-K) for every k ≥ 3 and n ≥ 2, ρ_min^{(k)}(n) ≤ (12·2^k − 4) log₂ n, stated without
  logarithm or real number: for all natural `p`, `q` with `n^q < 2^p` (i.e. `p/q > log₂ n` when
  `q ≥ 1`), `ρ_min^{(k)}(n) · q ≤ (12·2^k − 4) · p`. Equivalence, for `n ≥ 2`, `x = log₂ n > 0`,
  `λ = 12·2^k − 4`, `ρ = ρ_min^{(k)}(n)`: (⇒) `n^q < 2^p` gives `xq < p`, so `ρq ≤ λxq ≤ λp`.
  (⇐) if `ρ > λx`, pick a rational `p/q` (`q ≥ 1`) with `x < p/q < ρ/λ`: then `n^q < 2^p` and
  `ρq > λp`. (For `q = 0` the conclusion is `0 ≤ λp`.) Checked numerically below (k = 3, λ = 92).
* (FLOOR) for every k ≥ 3 and n ≥ 2, ⌈log₂(n + 1)⌉ ≤ ρ_min^{(k)}(n), as `n + 1 ≤ 2 ^ ρ_min^{(k)}(n)`
  (the log-free form of NGT-L1 = Q-RM-K.4, checked there). With (ALL-K) this is the claim's
  "ρ_min^{(k)}(n) = Θ(log n) for every fixed k ≥ 3": log₂(n + 1) ≤ ρ ≤ (12·2^k − 4) log₂ n.
Not part of the statement (as the row says): the closed form of D_k (compared below with Φ for
k = 3, 4 only as a check of `phi`), the machine checks of the scope, "92 log₂ n for k = 3" (the
instance k = 3 of ALL-K: 12·8 − 4 = 92, checked below), the order of the constant in k.

Axioms: none. NGT-L1 (Q-RM-K.4) is proved in this library (`RhoMinK.q_rm_k_4`) and is imported as a
theorem in the proof. Lemmas INT, SER, DOOR_k, NEST_k are parts of the written proof (R2.2, R2.9),
not ledger rows; they are to be proved.

Below the statement: small-case checks of the definitions against the program's data (no proof of
the statement, no `sorry`).
-/
import RhoMinK.Defs.Basic
import RhoMinK.Defs.Door

namespace RhoMinK

/-- **Q-RM-K.8 (Theorem ALL-K, with Proposition PHI and Proposition T_k).**
* (PHI) Φ maps door gadgets (strong form (G1)–(G3)) with k colours to door gadgets with k + 1
  colours, and |Φ(D)| = 2|D| − 1;
* (D_k) for k ≥ 2, D_k is a door gadget with k colours on 2^k + 1 vertices;
* (T_k) for k ≥ 3 and g = 2^k + 1, every member of 𝒯_k of height h is a k-block with c′ ≤ g,
  c ≤ 4g − 5, L ≤ (6g − 8)h + 2, ρ ≤ max(2, (12g − 16)h − g + 4);
* (ALL-K) for k ≥ 3, n ≥ 2: ρ_min^{(k)}(n) ≤ (12·2^k − 4) log₂ n, written as: for all `p`, `q`
  with `n^q < 2^p`, `ρ_min^{(k)}(n) · q ≤ (12·2^k − 4) · p`;
* (FLOOR, NGT-L1) for k ≥ 3, n ≥ 2: `n + 1 ≤ 2 ^ ρ_min^{(k)}(n)`. -/
def Stmt_Q_RM_K_8 : Prop :=
  (∀ (k : ℕ) (D : Blk k), IsDoor D → IsDoor (phi D) ∧ (phi D).size = 2 * D.size - 1) ∧
  (∀ k : ℕ, 2 ≤ k → IsDoor (doorK k) ∧ (doorK k).size = 2 ^ k + 1) ∧
  (∀ k : ℕ, 3 ≤ k → ∀ (B : Blk k) (h : ℕ), InT k B h →
      IsBlock B ∧
      CPLe B (2 ^ k + 1) ∧
      CLe B (4 * (2 ^ k + 1) - 5) ∧
      LLe B ((6 * (2 ^ k + 1) - 8) * h + 2) ∧
      RhoLe B (max 2 ((12 * (2 ^ k + 1) - 16) * h + 4 - (2 ^ k + 1)))) ∧
  (∀ k n : ℕ, 3 ≤ k → 2 ≤ n → ∀ p q : ℕ, n ^ q < 2 ^ p →
      rhoMinK k n * q ≤ (12 * 2 ^ k - 4) * p) ∧
  (∀ k n : ℕ, 3 ≤ k → 2 ≤ n → n + 1 ≤ 2 ^ rhoMinK k n)

/-! ## Small-case checks (not part of the statement) -/

-- D_k = Φ^{k−2}(D₂) is the gadget printed in R2.9 (closed-form numbering = numbering along H₁):
-- D₃ = (0..8; 0,5,1,2,3,4,6,7,8; 0,7,5,3,1,2,4,6,8) and D₄ (17 vertices); also the p2 auditor's
-- `_audit/w-429_code/D3.txt`. Sizes 2^k + 1 for k = 2..6.
example : (doorK 3).size = 9 ∧ (doorK 3).path 0 = List.range 9 ∧
    (doorK 3).path 1 = [0, 5, 1, 2, 3, 4, 6, 7, 8] ∧ (doorK 3).path 2 = [0, 7, 5, 3, 1, 2, 4, 6, 8] := by
  decide
example : (doorK 4).size = 17 ∧ (doorK 4).path 0 = List.range 17 ∧
    (doorK 4).path 1 = [0, 9, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16] ∧
    (doorK 4).path 2 = [0, 13, 9, 5, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 14, 15, 16] ∧
    (doorK 4).path 3 = [0, 15, 13, 11, 9, 7, 5, 3, 1, 2, 4, 6, 8, 10, 12, 14, 16] := by decide
#eval (List.range 5).map fun i => ((doorK (i + 2)).size, 2 ^ (i + 2) + 1)
-- [(5, 5), (9, 9), (17, 17), (33, 33), (65, 65)]

-- Colours 1..k of Φ(D) form D°[D′·E] (the claim's description of Φ): with the renaming ψ from the
-- substitution numbering (outer 0, inner D′ at 1..m, s at m + 1, outer R°, v after) to the door-path
-- numbering of `phi` (u′ = inner 0 ↦ m, inner w ≥ 1 ↦ w), for D = D₂ and D = D₃.
def psi (m x : ℕ) : ℕ := if x = 1 then m else if 2 ≤ x ∧ x ≤ m then x - 1 else x
example : ∀ c : Fin 2, (phi D2).path c.succ = ((subst D2 (series D2 (E 2))).path c).map (psi 5) := by
  decide
example : ∀ c : Fin 3,
    (phi (doorK 3)).path c.succ = ((subst (doorK 3) (series (doorK 3) (E 3))).path c).map (psi 9) := by
  decide

-- (G1), (G2), the numbering and the block property of D₂, D₃, D₄ (all of `IsDoor` except (G3)).
example : (2 ≤ 2 ∧ 4 ≤ D2.size ∧ IsBlock D2 ∧ (∀ c : Fin 2, c.val = 0 → D2.path c = List.range D2.size) ∧
    (∀ c : Fin 2, [1, 2] <:+: D2.path c) ∧ (∀ c : Fin 2, c.val ≠ 0 → ¬ ladj (D2.path c) 0 1)) := by
  decide
example : (4 ≤ (doorK 3).size ∧ IsBlock (doorK 3) ∧
    (∀ c : Fin 3, c.val = 0 → (doorK 3).path c = List.range (doorK 3).size) ∧
    (∀ c : Fin 3, [1, 2] <:+: (doorK 3).path c) ∧ (∀ c : Fin 3, c.val ≠ 0 → ¬ ladj ((doorK 3).path c) 0 1)) := by
  decide
example : (4 ≤ (doorK 4).size ∧ IsBlock (doorK 4) ∧
    (∀ c : Fin 4, c.val = 0 → (doorK 4).path c = List.range (doorK 4).size) ∧
    (∀ c : Fin 4, [1, 2] <:+: (doorK 4).path c) ∧ (∀ c : Fin 4, c.val ≠ 0 → ¬ ladj ((doorK 4).path c) 0 1)) := by
  decide
-- In D₃ = Φ(D₂) the door {0, 1} has colour 0 only, and the extra colour (index 3) of G⁺(D₃) is on
-- the door-path edges other than the door (1–2, 7–8) and on no other pair (0–7 is colour 2 only).
example : (∀ c : Fin 3, ¬ plusAdj (doorK 3) c.castSucc 0 1 ↔ c.val ≠ 0) ∧ plusAdj (doorK 3) 3 1 2 ∧
    plusAdj (doorK 3) 3 8 7 ∧ ¬ plusAdj (doorK 3) 3 0 1 ∧ ¬ plusAdj (doorK 3) 3 0 7 := by decide

-- PC paths: in G(D₂) the path u, x₀, x₁, v is not PC (u–x₀ colour 0 only, x₁–v colour 1 only, so the
-- slot would need a third colour); in G⁺(D₂) it is (slot in the extra colour); in D₃ the door-path
-- edges 4–5 and 5–6 carry colour 0 only, so 4, 5, 6 is PC in G⁺ (colour 0, then the extra colour)
-- but not in G; c′ excludes colour 0 on the first edge.
example : ¬ NPC (blkAdj D2) [0, 1, 2, 4] ∧ NPC (plusAdj D2) [0, 1, 2, 4] ∧
    ¬ NPC (blkAdj (doorK 3)) [4, 5, 6] ∧ NPC (plusAdj (doorK 3)) [4, 5, 6] ∧
    NAlt (blkAdj D2) none [0, 1, 2] ∧ ¬ NAlt (blkAdj D2) (some 0) [0, 1, 2] ∧
    NAlt (blkAdj D2) (some 0) [0, 3, 4] := by decide
-- `UsesEdge` reads the slot in either direction.
example : UsesEdge [0, 3, 2, 1, 4] 1 2 ∧ UsesEdge [0, 1, 2, 4] 1 2 ∧ ¬ UsesEdge [0, 1, 3, 2, 4] 1 2 := by
  decide

-- Series and substitution: sizes, and blocks; N(E, E) of 𝒯₃ is A₁ (17 vertices), N(A₁, A₁) is
-- A₂ (47), N(E, E) of 𝒯₄ has 33 vertices (R2.9: |N(B₁, B₂)| = |B₁| + |B₂| + 2g − 5; corpus and the
-- p2 audit: A₁, A₂ of k = 3 have 17, 47 vertices, A₁ of k = 4 has 33).
example : IsBlock (nodeN (doorK 3) (E 3) (E 3)) ∧ (nodeN (doorK 3) (E 3) (E 3)).size = 17 ∧
    (nodeN (doorK 3) (nodeN (doorK 3) (E 3) (E 3)) (nodeN (doorK 3) (E 3) (E 3))).size = 47 ∧
    IsBlock (nodeN (doorK 4) (E 4) (E 4)) ∧ (nodeN (doorK 4) (E 4) (E 4)).size = 33 := by decide
example : IsBlock (series D2 (E 2)) ∧ (series D2 (E 2)).path 1 = [0, 3, 1, 2, 4, 5] ∧
    IsBlock (subst (doorK 3) (E 3)) ∧ ∀ c : Fin 3, (subst (doorK 3) (E 3)).path c = (doorK 3).path c := by
  decide

section Checks

variable {k j : ℕ}

/-- Check helper: the colours `c` that can be put on the step `a → b` after a step whose possible
colours are `S` (`none` = first step without constraint), as in `NAlt`. -/
def stepCols (A : Fin j → ℕ → ℕ → Prop) [∀ c a b, Decidable (A c a b)]
    (S : Option (List (Fin j))) (a b : ℕ) : List (Fin j) :=
  (List.finRange j).filter fun c => decide (A c a b) &&
    (match S with | none => true | some S => S.any (· != c))

/-- Check helper: all PC paths (as vertex lists, reversed) of `A` on the vertices `< N` that extend
the reversed path `rev`, whose last step may have the colours `S`. Each vertex list once. -/
def pcFrom (A : Fin j → ℕ → ℕ → Prop) [∀ c a b, Decidable (A c a b)] (N : ℕ) :
    ℕ → List ℕ → Option (List (Fin j)) → List (List ℕ)
  | 0, rev, _ => [rev]
  | f + 1, rev, S => rev :: ((List.range N).flatMap fun w =>
      match rev with
      | [] => []
      | a :: _ => if rev.contains w then [] else
          let S' := stepCols A S a w
          if S'.isEmpty then [] else pcFrom A N f (w :: rev) (some S'))

/-- Check helper: the PC paths of `A` from `0` to `N − 1` through the slot `{1, 2}`. -/
def through (A : Fin j → ℕ → ℕ → Prop) [∀ c a b, Decidable (A c a b)] (N : ℕ) : List (List ℕ) :=
  ((pcFrom A N N [0] none).map List.reverse).filter fun l =>
    l.getLast? == some (N - 1) && decide (UsesEdge l 1 2)

/-- Check helper: (through-paths in G(D), those not beginning 0, 1, 2; the same in G⁺(D)). -/
def g3count (D : Blk k) : ℕ × ℕ × ℕ × ℕ :=
  let t := through (blkAdj D) D.size
  let tp := through (plusAdj D) D.size
  (t.length, (t.filter fun l => !decide ([0, 1, 2] <+: l)).length,
   tp.length, (tp.filter fun l => !decide ([0, 1, 2] <+: l)).length)

/-- Check helper: (c′, c, L, ρ) of a block by complete enumeration (`c0` = the door colour). -/
def quads (B : Blk k) (c0 : Fin k) : ℕ × ℕ × ℕ × ℕ :=
  let N := B.size
  let all := (List.range N).flatMap fun x => (pcFrom (blkAdj B) N N [x] none).map List.reverse
  let uv := all.filter fun l => l.head? == some 0 && l.getLast? == some (N - 1)
  let cp := ((pcFrom (blkAdj B) N N [0] (some [c0])).map List.reverse).filter fun l =>
    l.getLast? == some (N - 1)
  let ls := all.filter fun l => l.head? == some 0 || l.head? == some (N - 1) ||
    l.getLast? == some 0 || l.getLast? == some (N - 1)
  ((cp.map List.length).foldl max 0, (uv.map List.length).foldl max 0,
   (ls.map List.length).foldl max 0, (all.map List.length).foldl max 0)

end Checks

-- The enumerator agrees with the definitions on D₂ (G and G⁺): its paths from 0 are exactly the
-- lists from 0 of length ≤ 5 over 0..4 (all enumerated) that are `NPC`; and every enumerated
-- through-path of D₃ (G⁺) is `NPC (plusAdj (doorK 3))`.
/-- Check helper: all lists over `0, …, N − 1` that begin with `0` and have `1, …, N` entries. -/
def listsFrom0 (N : ℕ) : List (List ℕ) :=
  ((List.range N).foldl (fun (acc : List (List ℕ) × List (List ℕ)) _ =>
    let next := acc.2.flatMap fun l => (List.range N).map fun w => l ++ [w]
    (acc.1 ++ next, next)) ([[0]], [[0]])).1.filter (·.length ≤ N)
#eval
  let all := listsFrom0 5
  (all.length, (all.filter fun l => decide (NPC (blkAdj D2) l)).length,
   (pcFrom (blkAdj D2) 5 5 [0] none).length,
   decide (((all.filter fun l => decide (NPC (blkAdj D2) l))).toFinset =
     ((pcFrom (blkAdj D2) 5 5 [0] none).map List.reverse).toFinset),
   decide (((all.filter fun l => decide (NPC (plusAdj D2) l))).toFinset =
     ((pcFrom (plusAdj D2) 5 5 [0] none).map List.reverse).toFinset),
   (through (plusAdj (doorK 3)) 9).all fun l => decide (NPC (plusAdj (doorK 3)) l))

-- (G3) and the door property, data: (PC u–v paths through the slot in G(D), of them not beginning
-- u, x₀, x₁, the same in G⁺(D)), counted as distinct vertex sequences. The p2 auditor's complete
-- searches (`AUDIT__p2__…Q-RM-K.8.md` §3, table): D₂ 0 / 2, D₃ 16 / 20, D₄ 2,640 / 3,040, no
-- violation. (D₄ takes about a minute.)
#eval g3count D2
-- (0, 0, 2, 0)
#eval g3count (doorK 3)
-- (16, 0, 20, 0)
#eval g3count (doorK 4)
-- (2640, 0, 3040, 0)

-- The four quantities (c′, c, L, ρ): E (all 2), and A₁ = N(E, E) of 𝒯₃ on 17 vertices; the p2
-- audit's plain DFS: c = 17, c′ = 8, L = 17, ρ = 17 (bounds of T₃ at h = 1, g = 9: c′ ≤ 9, c ≤ 31,
-- L ≤ 48, ρ ≤ 87). (About a minute and a half.)
#eval quads (E 3) 0
-- (2, 2, 2, 2)
#eval quads (nodeN (doorK 3) (E 3) (E 3)) 0
-- (8, 17, 17, 17)
#eval let g := 2 ^ 3 + 1; (g, 4 * g - 5, (6 * g - 8) * 1 + 2, max 2 ((12 * g - 16) * 1 + 4 - g),
  max 2 ((12 * g - 16) * 0 + 4 - g))
-- (9, 31, 48, 87, 2)

-- k = 3: 12·2^3 − 4 = 92 (the 92 log₂ n of Theorem DOOR-LOG); k = 4: 188.
#eval (12 * 2 ^ 3 - 4, 12 * 2 ^ 4 - 4)
-- (92, 188)

-- The log-free form of (ALL-K) against the floating-point form `ρ ≤ 92 log₂ n` (k = 3).
-- For a fixed `q ≥ 1` the constraint `∀ p, n^q < 2^p → ρ q ≤ 92 p` is tightest at the least such
-- `p`, `Nat.log2 (n^q) + 1`; so the log-free form restricted to `1 ≤ q ≤ Q` is
-- `∀ q ≤ Q, ρ q ≤ 92 (Nat.log2 (n^q) + 1)` (exact in `p`, finite in `q`: it can only err towards
-- "true", near `ρ = 92 log₂ n`). With `Q = 1500`, for `2 ≤ n ≤ 40` and `ρ ≤ 600`, the list of
-- (n, ρ) where the two forms disagree:
#eval
  let Q := 1500
  ((List.range 39).flatMap fun n' =>
    let n := n' + 2
    let tight := (List.range Q).map fun q' => (q' + 1, Nat.log2 (n ^ (q' + 1)) + 1)
    (List.range 601).filterMap fun ρ =>
      let fl := decide (ρ.toFloat ≤ 92 * Float.log2 n.toFloat)
      let nat := tight.all fun (q, p) => decide (ρ * q ≤ 92 * p)
      if fl == nat then none else some (n, ρ))
-- []

end RhoMinK
