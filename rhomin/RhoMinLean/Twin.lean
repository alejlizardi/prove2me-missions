/-
# Small-case checks of the definitions (`#guard` evaluates `rho` / `rhoMin` themselves)

* ρ_min(1..8) against `Rho_Min_Lower_Bound/data/rho_min_values.csv` (1,2,3,4,5,6,5,6).
* the tower: C₁, C₂ built here from the gadget Y and the chain Ch (NEST §1, §6) as lists, compared
  with the explicit lists of NEST §6 / the handoff, and ρ(C₁) = 8, ρ(C₂) = 20 (`tower_runs.out`).
-/
import RhoMinLean.Defs
import Mathlib.Data.Fintype.Inv

namespace RhoMin

/-- The permutation of `Fin n` with values `l` (zero-based); `none` if `l` is not a permutation. -/
def permOfList (n : ℕ) (l : List ℕ) : Option (Equiv.Perm (Fin n)) :=
  match n with
  | 0 => some (Equiv.refl _)
  | m + 1 =>
    let f : Fin (m + 1) → Fin (m + 1) := fun i => ⟨l.getD i.val 0 % (m + 1), Nat.mod_lt _ (by omega)⟩
    if h : l.length = m + 1 ∧ (∀ i : Fin (m + 1), l.getD i.val 0 < m + 1) ∧ Function.Bijective f then
      some ⟨f, Fintype.bijInv h.2.2, Fintype.leftInverse_bijInv h.2.2, Fintype.rightInverse_bijInv h.2.2⟩
    else none

/-- ρ of the permutation given by a list of values (0 if the list is not a permutation). -/
def rhoL (l : List ℕ) : ℕ :=
  match permOfList l.length l with
  | some σ => rho σ
  | none => 0

/-! ### Gadgets and chains as lists of values (NEST §1) -/

/-- Y(τ) = (0, r+2, τ+2, 1) for τ of size r. -/
def gadgetL (τ : List ℕ) : List ℕ := [0, τ.length + 2] ++ τ.map (· + 2) ++ [1]

/-- direct sum of two permutations given as lists -/
def dsumL (a b : List ℕ) : List ℕ := a ++ b.map (· + a.length)

/-- Ch(τ₁..τ_K; ε) -/
def chainList (τs : List (List ℕ)) (ε : Bool) : List ℕ :=
  let body := τs.foldl (fun acc τ => dsumL acc (gadgetL τ)) []
  if ε then dsumL body [0] else body

/-- binary tower: τ₀ = (0), τ_d = Ch(τ_{d−1}, τ_{d−1}; 1) -/
def towerTau : ℕ → List ℕ
  | 0 => [0]
  | d + 1 => chainList [towerTau d, towerTau d] true

/-- C_d = Ch(τ_{d−1}, τ_{d−1}; 0), d ≥ 1 -/
def towerC (d : ℕ) : List ℕ := chainList [towerTau (d - 1), towerTau (d - 1)] false

def C1 : List ℕ := [0, 3, 2, 1, 4, 7, 6, 5]
def C2half : List ℕ := [0, 11, 2, 5, 4, 3, 6, 9, 8, 7, 10, 1]

#guard towerC 1 = C1
#guard towerC 2 = dsumL C2half C2half
#guard (towerC 3).length = 56
#guard (permOfList 8 C1).isSome

-- ρ(C₁) = 8, ρ(C₂) = 20 (tower_runs.out)
#guard rhoL C1 = 8
#guard rhoL (towerC 2) = 20

-- ρ_min(n), n = 1..7 (rho_min_values.csv: 1,2,3,4,5,6,5)
#guard rhoMin 1 = 1
#guard rhoMin 2 = 2
#guard rhoMin 3 = 3
#guard rhoMin 4 = 4
#guard rhoMin 5 = 5
#guard rhoMin 6 = 6
#guard rhoMin 7 = 5
#guard rhoMin 8 = 6

end RhoMin
