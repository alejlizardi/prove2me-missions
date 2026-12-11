import Definitions.Def_Cycbp_Sylvester

/-!
# Support definition `evl.inv_def`: the edge invariant `LInv k i a c` of the process on `P^Δ`

For indices `a, c` (of the endpoints of an edge present at time `i ≥ 1`), with `b = k − 1`:
* odd pair (`a + c` odd): `b^i − (a − c)` and `b^i + (a − c)` both lie in `Σ = (k−2)ℕ + kℕ`
  (`InSig`), i.e. `a − c ∈ A_i` and `c − a ∈ A_i` (main.tex (5.1), Lemma 5.3);
* even pair: `a = λ b − α (k−2) − β k`, `c = μ b − γ (k−2) − δ k` with `α, γ ≥ −1`,
  `β, δ, λ, μ ∈ ℕ` and `λ + μ + 1 ≤ b^(i−1)` (an unconditional, `≤` form of Lemma 5.4,
  which also implies Lemma 5.2: `a, c ≤ b^i − 1`).
-/

namespace Cycbp

/-- The invariant of an edge `{a, c}` (indices) at time `i` of the `C_k`-process on `P^Δ`. -/
def LInv (k i a c : ℕ) : Prop :=
  (¬ Even (a + c) →
      InSig k (((k : ℤ) - 1) ^ i - ((a : ℤ) - c)) ∧ InSig k (((k : ℤ) - 1) ^ i + ((a : ℤ) - c))) ∧
  (Even (a + c) →
      ∃ (lam mu bet del : ℕ) (alp gam : ℤ), -1 ≤ alp ∧ -1 ≤ gam ∧
        lam + mu + 1 ≤ (k - 1) ^ (i - 1) ∧
        (a : ℤ) = lam * ((k : ℤ) - 1) - alp * ((k : ℤ) - 2) - bet * k ∧
        (c : ℤ) = mu * ((k : ℤ) - 1) - gam * ((k : ℤ) - 2) - del * k)

end Cycbp
