/-
# Every n (stage 5): 2^ρ ≤ n^16 for all n ≥ 2

Construction (a simplification of NEST §6 (ii)/(iii), stated in STATUS): for odd r let T(r) = I_r (identity) if r ≤ 7
and T(r) = Ch(T(a), T(b); 1) with a + b = r − 7, a, b odd and balanced, otherwise. For n ≥ 8 let
σ_n = Ch(T(a), T(b); n mod 2) with a + b = n − 6 − (n mod 2). Every chain has K = 2, depth ≈ log₂ n, and Theorem N
gives ρ(σ_n) ≤ 14 ⌊log₂ n⌋ − 19.
-/
import RhoMinLean.Tower
import Mathlib.Data.Nat.Log

namespace RhoMin

/-- Ch(ga, gb; ·) values: gadget Y(ga) (size a + 3), gadget Y(gb) (size b + 3), then the identity. -/
def chain2V (a : ℕ) (ga : ℕ → ℕ) (b : ℕ) (gb : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < a + 3 then gadV a ga i
  else if i < a + 3 + (b + 3) then (a + 3) + gadV b gb (i - (a + 3)) else i

section c2
variable {a b : ℕ} {ga gb : ℕ → ℕ}

theorem c2_low {i : ℕ} (h : i < a + 3) : chain2V a ga b gb i = gadV a ga i := by
  unfold chain2V; rw [if_pos h]

theorem c2_mid {i : ℕ} (h1 : a + 3 ≤ i) (h2 : i < a + 3 + (b + 3)) :
    chain2V a ga b gb i = (a + 3) + gadV b gb (i - (a + 3)) := by
  unfold chain2V; rw [if_neg (Nat.not_lt.2 h1), if_pos h2]

theorem c2_top {i : ℕ} (h : a + 3 + (b + 3) ≤ i) : chain2V a ga b gb i = i := by
  unfold chain2V; rw [if_neg (by omega), if_neg (Nat.not_lt.2 h)]

variable (ha : a % 2 = 1) (gai : ∀ i < a, ga i < a) (hb : b % 2 = 1) (gbi : ∀ i < b, gb i < b)
include ha gai hb gbi

theorem c2_lt {i : ℕ} (hi : i < a + 3 + (b + 3)) : chain2V a ga b gb i < a + 3 + (b + 3) := by
  rcases Nat.lt_or_ge i (a + 3) with h | h
  · rw [c2_low h]; have := gadV_lt ha gai h; omega
  · rw [c2_mid h hi]; have := gadV_lt hb gbi (g := gb) (k := i - (a + 3)) (by omega); omega

theorem c2_inj (gaj : ∀ i < a, ∀ i' < a, ga i = ga i' → i = i')
    (gbj : ∀ i < b, ∀ i' < b, gb i = gb i' → i = i') {i i' : ℕ} (hi : i < a + 3 + (b + 3) + 1)
    (hi' : i' < a + 3 + (b + 3) + 1) (h : chain2V a ga b gb i = chain2V a ga b gb i') : i = i' := by
  have key : ∀ {i}, i < a + 3 + (b + 3) + 1 →
      (i < a + 3 ∧ chain2V a ga b gb i = gadV a ga i ∧ gadV a ga i < a + 3) ∨
      (a + 3 ≤ i ∧ i < a + 3 + (b + 3) ∧
        chain2V a ga b gb i = (a + 3) + gadV b gb (i - (a + 3)) ∧ gadV b gb (i - (a + 3)) < b + 3) ∨
      (i = a + 3 + (b + 3) ∧ chain2V a ga b gb i = i) := by
    intro i hi
    rcases Nat.lt_or_ge i (a + 3) with h1 | h1
    · exact Or.inl ⟨h1, c2_low h1, gadV_lt ha gai h1⟩
    rcases Nat.lt_or_ge i (a + 3 + (b + 3)) with h2 | h2
    · exact Or.inr (Or.inl ⟨h1, h2, c2_mid h1 h2, gadV_lt hb gbi (by omega)⟩)
    · exact Or.inr (Or.inr ⟨by omega, c2_top h2⟩)
  rcases key hi with ⟨x1, x2, x3⟩ | ⟨x1, x0, x2, x3⟩ | ⟨x1, x2⟩ <;>
    rcases key hi' with ⟨y1, y2, y3⟩ | ⟨y1, y0, y2, y3⟩ | ⟨y1, y2⟩ <;>
    rw [x2, y2] at h <;> try omega
  · exact gadV_inj ha gai gaj x1 y1 h
  · have := gadV_inj hb gbi gbj (k := i - (a + 3)) (k' := i' - (a + 3)) (by omega) (by omega)
      (by omega)
    omega

end c2

theorem c2_par {a b : ℕ} {ga gb : ℕ → ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hga : ∀ i, ga i % 2 = i % 2) (hgb : ∀ i, gb i % 2 = i % 2) (i : ℕ) :
    chain2V a ga b gb i % 2 = i % 2 := by
  rcases Nat.lt_or_ge i (a + 3) with h1 | h1
  · rw [c2_low h1]; exact gadV_par ha hga h1
  rcases Nat.lt_or_ge i (a + 3 + (b + 3)) with h2 | h2
  · rw [c2_mid h1 h2]; have := gadV_par hb hgb (k := i - (a + 3)) (by omega); omega
  · rw [c2_top h2]

/-! ### The balanced split and T(r) -/

/-- split an even m ≥ 2 into two odd numbers. -/
def spA (m : ℕ) : ℕ := if (m / 2) % 2 = 1 then m / 2 else m / 2 - 1
def spB (m : ℕ) : ℕ := if (m / 2) % 2 = 1 then m / 2 else m / 2 + 1

theorem sp_facts {m : ℕ} (hm : m % 2 = 0) (h2 : 2 ≤ m) :
    spA m % 2 = 1 ∧ spB m % 2 = 1 ∧ spA m + spB m = m ∧ spA m ≤ m / 2 + 1 ∧ spB m ≤ m / 2 + 1 := by
  unfold spA spB; split_ifs <;> omega

def T (r : ℕ) : ℕ → ℕ :=
  if h : r < 9 then id
  else chain2V (spA (r - 7)) (T (spA (r - 7))) (spB (r - 7)) (T (spB (r - 7)))
termination_by r
decreasing_by all_goals (simp only [spA, spB]; split_ifs <;> omega)

#guard (List.range 9).map (T 9) = towerTau 1
#guard (List.range 25).map (T 25) = towerTau 2

theorem T_small {r : ℕ} (h : r < 9) : T r = id := by rw [T, dif_pos h]

theorem T_big {r : ℕ} (h : ¬ r < 9) :
    T r = chain2V (spA (r - 7)) (T (spA (r - 7))) (spB (r - 7)) (T (spB (r - 7))) := by
  rw [T, dif_neg h]

/-- T(r) is an interior for every odd r. -/
theorem T_interior (r : ℕ) (hr : r % 2 = 1) :
    (∀ i < r, T r i < r) ∧ (∀ i < r, ∀ i' < r, T r i = T r i' → i = i') ∧ T r 0 = 0 ∧
    T r (r - 1) = r - 1 ∧ (∀ i, T r i % 2 = i % 2) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  by_cases h : r < 9
  · rw [T_small h]; exact ⟨fun i hi => hi, fun _ _ _ _ e => e, rfl, rfl, fun _ => rfl⟩
  obtain ⟨sa, sb, ss, la, lb⟩ := sp_facts (m := r - 7) (by omega) (by omega)
  obtain ⟨a1, a2, -, -, a5⟩ := ih _ (by omega) sa
  obtain ⟨b1, b2, -, -, b5⟩ := ih _ (by omega) sb
  rw [T_big h]
  refine ⟨fun i hi => ?_, fun i hi i' hi' e => ?_, ?_, ?_, c2_par sa sb a5 b5⟩
  · rcases Nat.lt_or_ge i (spA (r - 7) + 3 + (spB (r - 7) + 3)) with h1 | h1
    · have := c2_lt sa a1 sb b1 h1; omega
    · rw [c2_top h1]; exact hi
  · exact c2_inj sa a1 sb b1 a2 b2 (by omega) (by omega) e
  · rw [c2_low (by omega)]; simp [gadV]
  · rw [c2_top (by omega)]

/-! ### Two-piece chains with different interiors -/

def cp2 (q a : ℕ) (ga : ℕ → ℕ) (b : ℕ) (gb : ℕ → ℕ) (eps : Bool) : Pieces :=
  ⟨q, 2, fun j => if j = 0 then a else b, fun j => if j = 0 then ga else gb, eps⟩

section cp2
variable {q a b : ℕ} {ga gb : ℕ → ℕ} {eps : Bool}

theorem cp2_offs0 : (cp2 q a ga b gb eps).offs 0 = q := Pieces.offs_zero _
theorem cp2_offs1 : (cp2 q a ga b gb eps).offs 1 = q + (a + 3) := by
  rw [Pieces.offs_succ, Pieces.offs_zero]; simp [cp2]; omega
theorem cp2_offs2 : (cp2 q a ga b gb eps).offs 2 = q + (a + 3) + (b + 3) := by
  rw [Pieces.offs_succ, cp2_offs1]; simp [cp2]; omega

theorem fits_chain2 {f : ℕ → ℕ} (hq : q % 2 = 0) (ha : a % 2 = 1) (hb : b % 2 = 1)
    (gai : ∀ i < a, ga i < a) (gbi : ∀ i < b, gb i < b)
    (gaj : ∀ i < a, ∀ i' < a, ga i = ga i' → i = i') (gbj : ∀ i < b, ∀ i' < b, gb i = gb i' → i = i')
    (ga0 : ga 0 = 0) (gb0 : gb 0 = 0) (gal : ga (a - 1) = a - 1) (gbl : gb (b - 1) = b - 1)
    (hf : ∀ i < a + 3 + (b + 3) + (if eps then 1 else 0), f (q + i) = q + chain2V a ga b gb i) :
    Fits f (cp2 q a ga b gb eps) where
  peven := hq
  rodd := by intro j _; simp only [cp2]; split_ifs <;> assumption
  gin := by intro j _; simp only [cp2]; split_ifs <;> assumption
  ginj := by intro j _; simp only [cp2]; split_ifs <;> assumption
  g0 := by intro j _; simp only [cp2]; split_ifs <;> assumption
  glast := by intro j _; simp only [cp2]; split_ifs <;> assumption
  hf := by
    intro j hj k hk
    rcases (show j = 0 ∨ j = 1 by change j < 2 at hj; omega) with rfl | rfl
    · change k < a + 3 at hk
      change f (Pieces.offs _ 0 + k) = Pieces.offs _ 0 + gadV a ga k
      rw [cp2_offs0, hf k (by omega), c2_low hk]
    · change k < b + 3 at hk
      change f (Pieces.offs _ 1 + k) = Pieces.offs _ 1 + gadV b gb k
      rw [cp2_offs1, show q + (a + 3) + k = q + (a + 3 + k) by omega, hf _ (by omega),
        c2_mid (by omega) (by omega), Nat.add_sub_cancel_left]
      omega
  heps := by
    intro he
    change eps = true at he
    change f (Pieces.offs _ 2) = Pieces.offs _ 2
    rw [cp2_offs2, show q + (a + 3) + (b + 3) = q + (a + 3 + (b + 3)) by omega,
      hf _ (by rw [he]; simp), c2_top le_rfl]

end cp2

/-- The three bounds on a block S with corners c, w. -/
abbrev Bnd (f : ℕ → ℕ) (S : Finset ℕ) (c w R L M : ℕ) : Prop :=
  BoundR (Arc f) S R ∧ BoundL (Arc f) S c w L ∧ BoundM (Arc f) S c w M

/-- Any block of r positions: every bound ≥ r holds (used for the identity interiors I_r). -/
theorem leaf_bounds {f : ℕ → ℕ} {q r R L M : ℕ} (hR : r ≤ R) (hL : r ≤ L) (hM : r ≤ M) :
    Bnd f (Finset.Ico q (q + r)) q (q + r - 1) R L M := by
  have hc : (Finset.Ico q (q + r)).card = r := by simp
  refine ⟨fun l h1 _ h3 => ?_, fun l h1 _ h3 _ => ?_, fun l₁ l₂ h1 h2 _ _ h3 h4 hd _ _ => ?_⟩
  · have := length_le_card h1 h3; omega
  · have := length_le_card h1 h3; omega
  · have hnd : (l₁ ++ l₂).Nodup :=
      List.nodup_append.2 ⟨h1, h2, fun x hx y hy hxy => hd x hx (hxy ▸ hy)⟩
    have := length_le_card hnd (fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact h3 x hx
      · exact h4 x hx)
    rw [List.length_append] at this; omega

/-- **Theorem N for Ch(τ_a, τ_b; ε)** from bounds on the two interiors. -/
theorem chain2_bounds {f : ℕ → ℕ} {q a b : ℕ} {ga gb : ℕ → ℕ} {eps : Bool} {R L M n' cK : ℕ}
    (hF : Fits f (cp2 q a ga b gb eps))
    (Ha : Bnd f (Finset.Ico (q + 2) (q + 2 + a)) (q + 2) (q + 2 + a - 1) R L M)
    (Hb : Bnd f (Finset.Ico (q + (a + 3) + 2) (q + (a + 3) + 2 + b)) (q + (a + 3) + 2)
      (q + (a + 3) + 2 + b - 1) R L M)
    (hn' : n' = q + (a + 3) + (b + 3) + (if eps then 1 else 0)) (hcK : cK = q + (a + 3) + (b + 3)) :
    Bnd f (Finset.Ico q n') q cK (max (max R (M + 1)) (2 * 2 + 2 * L + 5)) (2 * 2 + L + 3)
      (2 * 2 + 2 * L + 7) := by
  set P := cp2 q a ga b gb eps
  have hC := isChain_of_fits hF
  have IH : ∀ j < P.toData.K, Bnd f (P.toData.I j) (P.toData.c j) (P.toData.w j) R L M := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 by change j < 2 at hj; omega) with rfl | rfl
    · have e1 : P.toData.I 0 = Finset.Ico (q + 2) (q + 2 + a) := by
        show Finset.Ico (P.offs 0 + 2) (P.offs 0 + 2 + a) = _; rw [cp2_offs0]
      have e2 : P.toData.c 0 = q + 2 := by show P.offs 0 + 2 = _; rw [cp2_offs0]
      have e3 : P.toData.w 0 = q + 2 + a - 1 := by
        show P.offs 0 + a + 1 = _; rw [cp2_offs0]; omega
      rw [e1, e2, e3]; exact Ha
    · have e1 : P.toData.I 1 = Finset.Ico (q + (a + 3) + 2) (q + (a + 3) + 2 + b) := by
        show Finset.Ico (P.offs 1 + 2) (P.offs 1 + 2 + b) = _; rw [cp2_offs1]
      have e2 : P.toData.c 1 = q + (a + 3) + 2 := by show P.offs 1 + 2 = _; rw [cp2_offs1]
      have e3 : P.toData.w 1 = q + (a + 3) + 2 + b - 1 := by
        show P.offs 1 + b + 1 = _; rw [cp2_offs1]; omega
      rw [e1, e2, e3]; exact Hb
  have hR := chainR hC (fun j hj => (IH j hj).1) (fun j hj => (IH j hj).2.1)
    (fun j hj => (IH j hj).2.2)
  have hL := chainL hC (fun j hj => (IH j hj).2.1)
  have hM := chainM hC (fun j hj => (IH j hj).2.1)
  have hX : P.toData.X = Finset.Ico q n' := by
    show Finset.Ico q (P.offs 2 + if eps then 1 else 0) = _; rw [cp2_offs2, hn']
  have hz0 : P.toData.z 0 = q := cp2_offs0
  have hzK : P.toData.z P.toData.K = cK := by show P.offs 2 = _; rw [cp2_offs2, hcK]
  have hK : P.toData.K = 2 := rfl
  rw [hX, hK] at hR
  rw [hX, hz0, hzK, hK] at hL hM
  exact ⟨hR, hL, hM⟩

/-- The values of T(r) at positions 2 + i of either gadget of its chain (the sub-interiors). -/
theorem c2_sub_a {a b : ℕ} {ga gb : ℕ → ℕ} {i : ℕ} (hi : i < a) :
    chain2V a ga b gb (2 + i) = ga i + 2 := by
  rw [c2_low (by omega), gadV_mid (by omega) (by omega), Nat.add_sub_cancel_left]

theorem c2_sub_b {a b : ℕ} {ga gb : ℕ → ℕ} {i : ℕ} (hi : i < b) :
    chain2V a ga b gb (a + 3 + 2 + i) = (a + 3) + (gb i + 2) := by
  rw [c2_mid (by omega) (by omega), show a + 3 + 2 + i - (a + 3) = 2 + i by omega,
    gadV_mid (by omega) (by omega), Nat.add_sub_cancel_left]

/-- **Bounds for T(r)**: if r < 2^{k+3}, then on the block of T(r): ρ ≤ 14k + 14, L ≤ 7k + 7, M₂ ≤ 14k + 14. -/
theorem T_bounds : ∀ (k r : ℕ) (f : ℕ → ℕ) (q : ℕ), r % 2 = 1 → r < 2 ^ (k + 3) → q % 2 = 0 →
    (∀ i < r, f (q + i) = q + T r i) →
    Bnd f (Finset.Ico q (q + r)) q (q + r - 1) (14 * k + 14) (7 * k + 7) (14 * k + 14)
  | 0, r, f, q, _, hlt, _, _ => leaf_bounds (by simp at hlt; omega) (by simp at hlt; omega)
      (by simp at hlt; omega)
  | k + 1, r, f, q, hr, hlt, hq, hS => by
    by_cases h : r < 9
    · exact leaf_bounds (by omega) (by omega) (by omega)
    obtain ⟨sa, sb, ss, la, lb⟩ := sp_facts (m := r - 7) (by omega) (by omega)
    set a := spA (r - 7)
    set b := spB (r - 7)
    obtain ⟨a1, a2, a3, a4, -⟩ := T_interior a sa
    obtain ⟨b1, b2, b3, b4, -⟩ := T_interior b sb
    have hT : T r = chain2V a (T a) b (T b) := T_big h
    have hp : 2 ^ (k + 1 + 3) = 2 * 2 ^ (k + 3) := by
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.pow_succ]; omega
    have hF : Fits f (cp2 q a (T a) b (T b) true) :=
      fits_chain2 hq sa sb a1 b1 a2 b2 a3 b3 a4 b4 (fun i hi => by
        rw [hS i (by simp at hi; omega), hT])
    have Ha := T_bounds k a f (q + 2) sa (by omega) (by omega) (fun i hi => by
      rw [show q + 2 + i = q + (2 + i) by omega, hS _ (by omega), hT, c2_sub_a hi]; omega)
    have Hb := T_bounds k b f (q + (a + 3) + 2) sb (by omega) (by omega) (fun i hi => by
      rw [show q + (a + 3) + 2 + i = q + (a + 3 + 2 + i) by omega, hS _ (by omega), hT, c2_sub_b hi]
      omega)
    obtain ⟨hR, hL, hM⟩ := chain2_bounds hF Ha Hb (n' := q + r) (cK := q + r - 1) (by simp; omega)
      (by omega)
    exact ⟨hR.mono (by omega), hL.mono (by omega), hM.mono (by omega)⟩

/-- **Every n ≥ 8**: σ_n = Ch(T(a), T(b); n mod 2) has ρ(σ_n) + 19 ≤ 14 ⌊log₂ n⌋. -/
theorem every_n {n : ℕ} (hn : 8 ≤ n) : ∃ σ : Equiv.Perm (Fin n), rho σ + 19 ≤ 14 * Nat.log 2 n := by
  have hL1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hL2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  obtain ⟨L, hL⟩ : ∃ L, Nat.log 2 n = L := ⟨_, rfl⟩
  rw [hL] at hL1 hL2 ⊢
  have hL3 : 3 ≤ L := by
    by_contra hc
    have : 2 ^ (L + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    simp at this; omega
  have hpL : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ]; omega
  have hL4 : 2 ^ (L - 3 + 3) = 2 ^ L := by rw [show L - 3 + 3 = L by omega]
  obtain ⟨eps, heps⟩ : ∃ eps : Bool, (if eps then 1 else 0) = n % 2 :=
    ⟨decide (n % 2 = 1), by by_cases h : n % 2 = 1 <;> simp [h] <;> omega⟩
  obtain ⟨sa, sb, ss, la, lb⟩ := sp_facts (m := n - 6 - n % 2) (by omega) (by omega)
  generalize spA (n - 6 - n % 2) = a at sa ss la
  generalize spB (n - 6 - n % 2) = b at sb ss lb
  obtain ⟨a1, a2, a3, a4, a5⟩ := T_interior a sa
  obtain ⟨b1, b2, b3, b4, b5⟩ := T_interior b sb
  have hnab : n = a + 3 + (b + 3) + n % 2 := by omega
  have hlt : ∀ i < n, chain2V a (T a) b (T b) i < n := by
    intro i hi
    rcases Nat.lt_or_ge i (a + 3 + (b + 3)) with h | h
    · have := c2_lt sa a1 sb b1 (ga := T a) (gb := T b) h; omega
    · rw [c2_top h]; exact hi
  obtain ⟨σ, hσ⟩ := perm_of_fun n _ hlt
    (fun i hi i' hi' e => c2_inj sa a1 sb b1 a2 b2 (by omega) (by omega) e)
  have hF : Fits (chain2V a (T a) b (T b)) (cp2 0 a (T a) b (T b) eps) :=
    fits_chain2 rfl sa sb a1 b1 a2 b2 a3 b3 a4 b4 (fun i _ => by simp)
  have Ha := T_bounds (L - 3) a (chain2V a (T a) b (T b)) (0 + 2) sa (by omega) (by omega)
    (fun i hi => by rw [show 0 + 2 + i = 2 + i by omega, c2_sub_a hi]; omega)
  have Hb := T_bounds (L - 3) b (chain2V a (T a) b (T b)) (0 + (a + 3) + 2) sb (by omega)
    (by omega) (fun i hi => by rw [show 0 + (a + 3) + 2 + i = a + 3 + 2 + i by omega, c2_sub_b hi]; omega)
  obtain ⟨hR, -, -⟩ := chain2_bounds hF Ha Hb (n' := n) (cK := n - n % 2) (by rw [heps]; omega)
    (by omega)
  rw [← Finset.range_eq_Ico] at hR
  have := rho_le_of_bound σ _ hσ (c2_par sa sb a5 b5) hR
  exact ⟨σ, by omega⟩

/-- **Stage 5**: every n ≥ 2 has a permutation with 2^ρ ≤ n^14 (NEST: n^16). -/
theorem upper_bound14 {n : ℕ} (hn : 2 ≤ n) : ∃ σ : Equiv.Perm (Fin n), 2 ^ rho σ ≤ n ^ 14 := by
  by_cases h : n < 8
  · refine ⟨Equiv.refl _, ?_⟩
    calc 2 ^ rho (Equiv.refl (Fin n)) ≤ 2 ^ 14 :=
          Nat.pow_le_pow_right (by decide) (by have := rho_le (Equiv.refl (Fin n)); omega)
      _ ≤ n ^ 14 := Nat.pow_le_pow_left hn 14
  · obtain ⟨σ, hσ⟩ := every_n (n := n) (by omega)
    refine ⟨σ, ?_⟩
    calc 2 ^ rho σ ≤ 2 ^ (Nat.log 2 n * 14) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ Nat.log 2 n) ^ 14 := Nat.pow_mul _ _ _
      _ ≤ n ^ 14 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 14

end RhoMin
