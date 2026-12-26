/-
# Q-RM-K.4 — the logarithmic floor for every number of colours (fidelity set: statement only)

Ledger row (rhomin, Q-RM-K.4, written proof `RM-K/FINDINGS.md#R1.1`, part (L)):
  claim: For every k >= 2 and n >= 1: rho_min^{(k)}(n) >= ceil(log2(n+1)).
  scope: all k >= 2, all n >= 1.

Stated without logarithm: for a natural number r, `⌈log₂(n+1)⌉ ≤ r ↔ n + 1 ≤ 2 ^ r`
(`Nat.clog 2 (n+1) ≤ r ↔ n + 1 ≤ 2 ^ r`; checked below for small n, r by `#eval`).

Axioms: none. The input the written proof cites, NGT-D24 = Q-RM-BS.2 (Theorem LOG,
`n + 1 ≤ 2 ^ ρ(σ)` for n ≥ 1), is proved in `prove2me-missions` as `RhoMin.lower_bound`
(library `RhoMinLean`) and is imported as a theorem in the proof, not assumed.

Below the statement: small-case checks of the definitions against the two-colour library and the
program's data (no proof of the statement, no `sorry`).
-/
import RhoMinK.Defs.Basic
import RhoMinLean.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Log

namespace RhoMinK

/-- **Q-RM-K.4.** For every `k ≥ 2` and `n ≥ 1`: `⌈log₂(n+1)⌉ ≤ ρ_min^{(k)}(n)`,
written as `n + 1 ≤ 2 ^ ρ_min^{(k)}(n)`. -/
def Stmt_Q_RM_K_4 : Prop :=
  ∀ k n : ℕ, 2 ≤ k → 1 ≤ n → n + 1 ≤ 2 ^ rhoMinK k n

/-! ## Small-case checks (not part of the statement) -/

-- The log-free form is the ceiling-log form (small range).
#eval (List.range 40).all fun n => (List.range 8).all fun r =>
    decide (Nat.clog 2 (n + 1) ≤ r ↔ n + 1 ≤ 2 ^ r)
-- true

-- Embedding of the two-colour object: with `H = ![1, σ]` (colour 0 = the position path P,
-- colour 1 = the value path V of `RhoMinLean`), the PC paths with `m` vertices are exactly those
-- of `RhoMin` (all `σ ∈ S_4`, all `m ≤ 4`), and `rhoK ![1, σ] = RhoMin.rho σ` (all `σ ∈ S_5`).

/-- Check helper: the set of PC paths of `H` with `m` vertices. -/
def kpcSet {k n : ℕ} (H : Fin k → Equiv.Perm (Fin n)) (m : ℕ) : Finset (List (Fin n)) :=
  ((Finset.univ : Finset (Fin m → Fin n)).image List.ofFn).filter fun l => IsKPC H l

#eval decide (∀ σ : Equiv.Perm (Fin 4), ∀ m : Fin 5,
  kpcSet (![1, σ] : Fin 2 → Equiv.Perm (Fin 4)) m = ((RhoMin.pcs σ m).map Prod.snd).toFinset)
-- true

#eval decide (∀ σ : Equiv.Perm (Fin 5), rhoK (![1, σ] : Fin 2 → Equiv.Perm (Fin 5)) = RhoMin.rho σ)
-- true

-- Two colours: `ρ_min^{(2)}(n) = n` for `n ≤ 4`, as `RhoMin.rhoMin` (corpus: `= n` for `n ≤ 6`).
#eval ((List.range 5).map fun n => rhoMinK 2 n, (List.range 5).map RhoMin.rhoMin)
-- ([0, 1, 2, 3, 4], [0, 1, 2, 3, 4])

-- Three and four colours: `ρ_min^{(k)}(n) = n` at tiny `n` (RM-K R1.2: the first deficit for
-- three colours is at `n = 11`).
#eval ((List.range 4).map fun n => rhoMinK 3 n, (List.range 4).map fun n => rhoMinK 4 n)
-- ([0, 1, 2, 3], [0, 1, 2, 3])

/-- Check helper: the Hamiltonian path visiting `o 0, o 1, …` (`pos` = its inverse, vertex ↦
position). -/
def ofOrder {n : ℕ} (o pos : Fin n → Fin n) (h1 : ∀ x, o (pos x) = x) (h2 : ∀ x, pos (o x) = x) :
    Equiv.Perm (Fin n) := ⟨pos, o, h1, h2⟩

/-- The ρ_min^{(3)}(11) witness of the corpus (RM-K R1.2: H₁ = id, H₂ = 0,1,2,3,4,6,7,8,5,9,10,
H₃ = 0,1,5,2,3,4,6,7,8,9,10; ρ = 10): a PC path with 10 vertices. -/
def W11 : Fin 3 → Equiv.Perm (Fin 11) :=
  ![1,
    ofOrder ![0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10] ![0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]
      (by decide) (by decide),
    ofOrder ![0, 1, 5, 2, 3, 4, 6, 7, 8, 9, 10] ![0, 1, 3, 4, 5, 2, 6, 7, 8, 9, 10]
      (by decide) (by decide)]

example : IsKPC W11 [0, 1, 2, 3, 4, 5, 9, 8, 7, 6] := by decide

/-- The detour gadget W(3) of RM-K R1.3 (backbone 0..7, detour vertex 8 in the gaps 0, 3, 6; the
chain C(3,1;0), n = 9, ρ = 9): a PC Hamiltonian path. -/
def Wk3 : Fin 3 → Equiv.Perm (Fin 9) :=
  ![ofOrder ![0, 8, 1, 2, 3, 4, 5, 6, 7] ![0, 2, 3, 4, 5, 6, 7, 8, 1] (by decide) (by decide),
    ofOrder ![0, 1, 2, 3, 8, 4, 5, 6, 7] ![0, 1, 2, 3, 5, 6, 7, 8, 4] (by decide) (by decide),
    ofOrder ![0, 1, 2, 3, 4, 5, 6, 8, 7] ![0, 1, 2, 3, 4, 5, 6, 8, 7] (by decide) (by decide)]

example : IsKPC Wk3 [0, 8, 7, 6, 5, 4, 3, 2, 1] := by decide

/-- A step may not repeat the colour of the step before: in W(3) the path 0 –8– 1 uses colour 0
twice (8 is joined to 0 and to 1 by colour 0 only), so it is not PC. -/
example : ¬ IsKPC Wk3 [0, 8, 1] := by decide

/-- A two-colour instance on 7 vertices with no PC Hamiltonian path (V visits 0,1,4,3,2,5,6):
the k-colour `rhoK` agrees with `RhoMin.rho` below `n` as well (both 6). Adding a third colour
equal to the second (the tuples are arbitrary: repeated paths are allowed, as in "minimum over
all k-tuples") gives 7, since the doubled V-edges may then be used twice in a row. -/
def s7 : Equiv.Perm (Fin 7) :=
  ofOrder ![0, 1, 4, 3, 2, 5, 6] ![0, 1, 4, 3, 2, 5, 6] (by decide) (by decide)

#eval (rhoK (![1, s7] : Fin 2 → Equiv.Perm (Fin 7)), RhoMin.rho s7,
  rhoK (![1, s7, s7] : Fin 3 → Equiv.Perm (Fin 7)))
-- (6, 6, 7)

end RhoMinK
