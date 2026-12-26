/-
# The Prove2Me mission statements of the k-colour library, as stand-alone theorems

New file (the library files are copied unchanged from `perry-lean/rhomin-k`). Each theorem below is
one mission statement: explicit binders, namespace `RhoMinK`, proved from the library theorems
(`RhoMinK.q_rm_k_4` and the lemmas of namespace `RhoMinK.DK` behind `RhoMinK.q_rm_k_8`). The only
new argument is the passage from the log-free form of Theorem ALL-K to the real logarithm
(`rhoMinK_le_logb`) and to the ceiling logarithm (`clog_le_rhoMinK`).

Statements, in dependency order:
* `series_bounds`       Lemma SER (series of two blocks)
* `subst_door_bounds`   Lemma DOOR_k (substitution into a door gadget: block, c′, c)
* `subst_nest_bounds`   Lemma NEST_k (substitution into a door gadget: L, ρ)
* `phi_inner_slot`      Proposition PHI, Step 2 of the proof of (G3)
* `G3_phi`              Proposition PHI, property (G3)
* `phi_isDoor`          Proposition PHI
* `doorK_isDoor`        the gadgets D_k
* `inT_bounds`          Proposition T_k
* `rhoMinK_le_of_rhoLe` a block gives an upper bound on ρ_min^{(k)}(|B|)
* `rhoMinK_mul_le_of_pow_lt`   Theorem ALL-K, log-free
* `add_one_le_two_pow_rhoMinK` the floor, log-free
* `clog_le_rhoMinK`     GOAL: ⌈log₂(n + 1)⌉ ≤ ρ_min^{(k)}(n)
* `rhoMinK_le_logb`     GOAL: ρ_min^{(k)}(n) ≤ (12·2^k − 4) log₂ n
-/
import RhoMinK.Rows.Q_RM_K_8.Dk
import RhoMinK.Rows.Q_RM_K_8.Tk
import RhoMinK.Rows.Q_RM_K_4.Proof
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace RhoMinK

/-- **Lemma SER** (series of two blocks): B₁ · B₂ is a block, and
c′(B₁·B₂) ≤ c′(B₁) + c(B₂) − 1, L(B₁·B₂) ≤ max(L₁, L₂, c₁ + L₂ − 1, c₂ + L₁ − 1),
ρ(B₁·B₂) ≤ max(ρ₁, ρ₂, L₁ + L₂ − 1). -/
theorem series_bounds (k : ℕ) (B₁ B₂ : Blk k) (h₁ : IsBlock B₁) (h₂ : IsBlock B₂) :
    IsBlock (series B₁ B₂) ∧
    (∀ a b : ℕ, CPLe B₁ a → CLe B₂ b → CPLe (series B₁ B₂) (a + b - 1)) ∧
    (∀ c₁ c₂ L₁ L₂ : ℕ, CLe B₁ c₁ → CLe B₂ c₂ → LLe B₁ L₁ → LLe B₂ L₂ →
      LLe (series B₁ B₂) (max (max L₁ L₂) (max (c₁ + L₂ - 1) (c₂ + L₁ - 1)))) ∧
    (∀ ρ₁ ρ₂ L₁ L₂ : ℕ, RhoLe B₁ ρ₁ → RhoLe B₂ ρ₂ → LLe B₁ L₁ → LLe B₂ L₂ →
      RhoLe (series B₁ B₂) (max (max ρ₁ ρ₂) (L₁ + L₂ - 1))) :=
  ⟨DK.series_isBlock h₁ h₂, fun _ _ ha hb => DK.ser_cp h₁ h₂ ha hb,
    fun _ _ _ _ hc₁ hc₂ hL₁ hL₂ => DK.ser_L h₁ h₂ hc₁ hc₂ hL₁ hL₂,
    fun _ _ _ _ hr₁ hr₂ hL₁ hL₂ => DK.ser_rho h₁ h₂ hr₁ hr₂ hL₁ hL₂⟩

/-- **Lemma DOOR_k**: for a door gadget D with k ≥ 3 colours and a block B, D[B] is a block,
c′(D[B]) ≤ |D| and c(D[B]) ≤ max(|D|, |D| − 2 + c′(B)). -/
theorem subst_door_bounds (k : ℕ) (hk : 3 ≤ k) (D B : Blk k) (hD : IsDoor D) (hB : IsBlock B) :
    IsBlock (subst D B) ∧ CPLe (subst D B) D.size ∧
    (∀ c' : ℕ, CPLe B c' → CLe (subst D B) (max D.size (D.size - 2 + c'))) :=
  ⟨DK.subst_isBlock hD hB, DK.door_cp hD hB hk, fun _ hc' => DK.door_c hD hB hk hc'⟩

/-- **Lemma NEST_k**: for a door gadget D and a block B with L(B) ≤ L (L ≥ 2),
L(D[B]) ≤ L + |D| − 1 and ρ(D[B]) ≤ max(ρ(B), 2L + |D| − 2). -/
theorem subst_nest_bounds (k : ℕ) (D B : Blk k) (hD : IsDoor D) (hB : IsBlock B) (L : ℕ)
    (hL : LLe B L) (hL2 : 2 ≤ L) :
    LLe (subst D B) (L + D.size - 1) ∧
    (∀ ρ : ℕ, RhoLe B ρ → RhoLe (subst D B) (max ρ (2 * L + D.size - 2))) :=
  ⟨DK.nest_L hD hB hL hL2, fun _ hρ => DK.nest_rho hD hB hL hL2 hρ⟩

/-- **Proposition PHI, Step 2 of (G3)**: in G⁺(Φ(D)), a PC path from u′ (= `D.size`) to v′
(= `D.size - 1`) whose other vertices lie in the inner copy (`1, …, D.size - 2`) and which uses the
slot edge `{1, 2}` begins u′, x₀′ (= `1`). -/
theorem phi_inner_slot (k : ℕ) (D : Blk k) (hD : IsDoor D) (M : List ℕ)
    (hM : ∀ y ∈ M, 1 ≤ y ∧ y + 2 ≤ D.size)
    (hP : NPC (plusAdj (phi D)) (D.size :: (M ++ [D.size - 1])))
    (hu : UsesEdge (D.size :: (M ++ [D.size - 1])) 1 2) : ∃ r, M = 1 :: r :=
  DK.step2 hD hM ((npc_iff _ _).1 hP).1 ((npc_iff _ _).1 hP).2 hu

/-- **Proposition PHI, (G3)**: Φ of a door gadget satisfies (G3). -/
theorem G3_phi (k : ℕ) (D : Blk k) (hD : IsDoor D) : G3 (phi D) :=
  DK.phi_G3 hD

/-- **Proposition PHI**: Φ maps a door gadget with k colours to a door gadget with k + 1 colours,
and |Φ(D)| = 2|D| − 1. -/
theorem phi_isDoor (k : ℕ) (D : Blk k) (hD : IsDoor D) :
    IsDoor (phi D) ∧ (phi D).size = 2 * D.size - 1 :=
  DK.phi_door hD

/-- **The gadgets D_k**: for k ≥ 2, D_k is a door gadget with k colours on 2^k + 1 vertices. -/
theorem doorK_isDoor (k : ℕ) (hk : 2 ≤ k) : IsDoor (doorK k) ∧ (doorK k).size = 2 ^ k + 1 :=
  DK.doorK_door k hk

/-- **Proposition T_k**: for k ≥ 3 and g = 2^k + 1, every member of 𝒯_k of height h is a block
with c′ ≤ g, c ≤ 4g − 5, L ≤ (6g − 8)h + 2 and ρ ≤ max(2, (12g − 16)h + 4 − g). -/
theorem inT_bounds (k : ℕ) (hk : 3 ≤ k) (B : Blk k) (h : ℕ) (hB : InT k B h) :
    IsBlock B ∧
    CPLe B (2 ^ k + 1) ∧
    CLe B (4 * (2 ^ k + 1) - 5) ∧
    LLe B ((6 * (2 ^ k + 1) - 8) * h + 2) ∧
    RhoLe B (max 2 ((12 * (2 ^ k + 1) - 16) * h + 4 - (2 ^ k + 1))) := by
  have hD := DK.doorK_door k (by omega)
  exact DK.tk hk hD.1 hD.2 B h hB

/-- **From a block to ρ_min**: a k-block B all of whose PC paths have at most ρ vertices gives
ρ_min^{(k)}(|B|) ≤ ρ. -/
theorem rhoMinK_le_of_rhoLe (k : ℕ) (B : Blk k) (hB : IsBlock B) (ρ : ℕ) (hρ : RhoLe B ρ) :
    rhoMinK k B.size ≤ ρ :=
  DK.rhoMinK_le_blk hB hρ

/-- **Theorem ALL-K**, log-free: for k ≥ 3, n ≥ 2 and all p, q with n^q < 2^p,
ρ_min^{(k)}(n) · q ≤ (12·2^k − 4) · p. -/
theorem rhoMinK_mul_le_of_pow_lt (k n : ℕ) (hk : 3 ≤ k) (hn : 2 ≤ n) (p q : ℕ)
    (hpq : n ^ q < 2 ^ p) : rhoMinK k n * q ≤ (12 * 2 ^ k - 4) * p := by
  have hD := DK.doorK_door k (by omega)
  exact DK.allk hk hD.1 hD.2 n hn p q hpq

/-- **The floor**, log-free: for k ≥ 2 and n ≥ 1, n + 1 ≤ 2^{ρ_min^{(k)}(n)}. -/
theorem add_one_le_two_pow_rhoMinK (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    n + 1 ≤ 2 ^ rhoMinK k n :=
  q_rm_k_4 k n hk hn

/-- **Goal (lower bound)**: for k ≥ 2 and n ≥ 1, ⌈log₂(n + 1)⌉ ≤ ρ_min^{(k)}(n). -/
theorem clog_le_rhoMinK (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    Nat.clog 2 (n + 1) ≤ rhoMinK k n :=
  Nat.clog_le_of_le_pow (add_one_le_two_pow_rhoMinK k n hk hn)

/-- **Goal (upper bound, Theorem ALL-K)**: for k ≥ 3 and n ≥ 2,
ρ_min^{(k)}(n) ≤ (12·2^k − 4) log₂ n (real arithmetic). -/
theorem rhoMinK_le_logb (k n : ℕ) (hk : 3 ≤ k) (hn : 2 ≤ n) :
    (rhoMinK k n : ℝ) ≤ (12 * 2 ^ k - 4) * Real.logb 2 n := by
  have h8 : (8 : ℝ) ≤ 2 ^ k := by
    have : (2 : ℝ) ^ 3 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    norm_num at this; exact this
  set lam : ℝ := 12 * 2 ^ k - 4 with hlam
  have hlam0 : 0 < lam := by rw [hlam]; linarith
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  set x : ℝ := Real.logb 2 n with hx
  have hx0 : 0 < x := Real.logb_pos (by norm_num) hn1
  have hcast : (((12 * 2 ^ k - 4 : ℕ)) : ℝ) = lam := by
    have h4 : 4 ≤ 12 * 2 ^ k := by
      have := Nat.one_le_two_pow (n := k); omega
    rw [Nat.cast_sub h4, hlam]; push_cast; ring
  -- for every q: ρ q ≤ λ (q x + 1)
  have key : ∀ q : ℕ, (rhoMinK k n : ℝ) * q ≤ lam * (q * x + 1) := by
    intro q
    have hqx : 0 ≤ (q : ℝ) * x := mul_nonneg (Nat.cast_nonneg q) hx0.le
    set p : ℕ := ⌊(q : ℝ) * x⌋₊ + 1 with hp
    have hp1 : (q : ℝ) * x < p := by rw [hp]; push_cast; exact Nat.lt_floor_add_one _
    have hp2 : (p : ℝ) ≤ q * x + 1 := by
      rw [hp]; push_cast; linarith [Nat.floor_le hqx]
    have hpow : n ^ q < 2 ^ p := by
      have hnx : (n : ℝ) = (2 : ℝ) ^ x :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
      have : ((n ^ q : ℕ) : ℝ) < ((2 ^ p : ℕ) : ℝ) := by
        push_cast
        rw [hnx, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) p]
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      exact_mod_cast this
    have h := rhoMinK_mul_le_of_pow_lt k n hk hn p q hpow
    have hc : ((rhoMinK k n * q : ℕ) : ℝ) ≤ (((12 * 2 ^ k - 4) * p : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_mul, hcast] at hc
    calc (rhoMinK k n : ℝ) * q ≤ lam * p := hc
      _ ≤ lam * (q * x + 1) := mul_le_mul_of_nonneg_left hp2 hlam0.le
  by_contra hcon
  rw [not_le] at hcon
  set ε : ℝ := (rhoMinK k n : ℝ) - lam * x with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨q, hq⟩ := exists_nat_gt (lam / ε)
  have h1 := key q
  have h2 : lam < q * ε := by rwa [div_lt_iff₀ hε0] at hq
  have : (q : ℝ) * ε ≤ lam := by rw [hε]; nlinarith
  linarith

end RhoMinK
