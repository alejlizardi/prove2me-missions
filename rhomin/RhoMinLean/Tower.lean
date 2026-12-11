/-
# The binary tower (NEST §6): ρ(C_d) ≤ 14d − 3 at n = 2^{d+3} − 8

Values on ℕ. `chainV s g` = Ch(g, g; ·) for an interior `g` of size `s`: two gadgets Y(g) of size s + 3, then the
identity (for ε = 1 the next position is the appended fixed point). τ₀ = (0), τ_{d+1} = Ch(τ_d, τ_d; 1) of size
`ts (d+1) = 2 (ts d + 3) + 1`; C_d = Ch(τ_{d−1}, τ_{d−1}; 0) has the values `chainV (ts (d−1)) (tau (d−1))` on
[0, 2 (ts (d−1) + 3)).
-/
import RhoMinLean.Gadget
import RhoMinLean.Twin

namespace RhoMin

def chainV (s : ℕ) (g : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < s + 3 then gadV s g i else if i < 2 * (s + 3) then (s + 3) + gadV s g (i - (s + 3)) else i

def ts : ℕ → ℕ
  | 0 => 1
  | d + 1 => 2 * (ts d + 3) + 1

def tau : ℕ → ℕ → ℕ
  | 0 => id
  | d + 1 => chainV (ts d) (tau d)

-- the value functions agree with the list construction of `Twin` (NEST §6)
#guard (List.range (ts 2)).map (tau 2) = towerTau 2
#guard (List.range (2 * (ts 0 + 3))).map (chainV (ts 0) (tau 0)) = towerC 1
#guard (List.range (2 * (ts 1 + 3))).map (chainV (ts 1) (tau 1)) = towerC 2
#guard (List.range (2 * (ts 2 + 3))).map (chainV (ts 2) (tau 2)) = towerC 3

theorem ts_odd : ∀ d, ts d % 2 = 1
  | 0 => rfl
  | d + 1 => by simp only [ts]; omega

theorem ts_pow : ∀ d, ts d + 7 = 2 ^ (d + 3)
  | 0 => rfl
  | d + 1 => by have := ts_pow d; simp only [ts, Nat.pow_succ] at *; omega

/-! ### Gadget values: injectivity and parity -/

section gad2
variable {r : ℕ} {g : ℕ → ℕ} (hr : r % 2 = 1) (gin : ∀ i < r, g i < r)
  (ginj : ∀ i < r, ∀ i' < r, g i = g i' → i = i')

include hr gin ginj in
theorem gadV_inj {k k' : ℕ} (hk : k < r + 3) (hk' : k' < r + 3) (h : gadV r g k = gadV r g k') :
    k = k' := by
  by_cases h0 : k' = 0
  · subst h0; exact (gadV_eq_zero hr gin hk).1 (by rw [h]; simp [gadV])
  by_cases h1 : k' = 1
  · subst h1; exact (gadV_eq_top hr gin hk).1 (by rw [h]; simp [gadV])
  by_cases h2 : k' = r + 2
  · subst h2; exact (gadV_eq_one hr gin hk).1 (by rw [h]; simp [gadV])
  by_cases g0 : k = 0
  · subst g0; exact ((gadV_eq_zero hr gin hk').1 (by rw [← h]; simp [gadV])).symm
  by_cases g1 : k = 1
  · subst g1; exact ((gadV_eq_top hr gin hk').1 (by rw [← h]; simp [gadV])).symm
  by_cases g2 : k = r + 2
  · subst g2; exact ((gadV_eq_one hr gin hk').1 (by rw [← h]; simp [gadV])).symm
  unfold gadV at h
  rw [if_neg g0, if_neg g1, if_pos (by omega), if_neg h0, if_neg h1, if_pos (by omega)] at h
  have := ginj (k - 2) (by omega) (k' - 2) (by omega) (by omega)
  omega

end gad2

theorem gadV_par {r : ℕ} {g : ℕ → ℕ} (hr : r % 2 = 1) (hg : ∀ i, g i % 2 = i % 2) {k : ℕ}
    (hk : k < r + 3) : gadV r g k % 2 = k % 2 := by
  unfold gadV; split_ifs <;> try omega
  have := hg (k - 2); omega

/-! ### τ_d is an interior -/

theorem chainV_low {s : ℕ} {g : ℕ → ℕ} {i : ℕ} (h : i < s + 3) : chainV s g i = gadV s g i := by
  unfold chainV; rw [if_pos h]

theorem chainV_mid {s : ℕ} {g : ℕ → ℕ} {i : ℕ} (h1 : s + 3 ≤ i) (h2 : i < 2 * (s + 3)) :
    chainV s g i = (s + 3) + gadV s g (i - (s + 3)) := by
  unfold chainV; rw [if_neg (Nat.not_lt.2 h1), if_pos h2]

theorem chainV_top {s : ℕ} {g : ℕ → ℕ} {i : ℕ} (h : 2 * (s + 3) ≤ i) : chainV s g i = i := by
  unfold chainV; rw [if_neg (by omega), if_neg (Nat.not_lt.2 h)]

section chain
variable {s : ℕ} {g : ℕ → ℕ} (hs : s % 2 = 1) (gin : ∀ i < s, g i < s)
  (ginj : ∀ i < s, ∀ i' < s, g i = g i' → i = i')

include hs gin in
theorem chainV_lt {i : ℕ} (hi : i < 2 * (s + 3) + 1) : chainV s g i < 2 * (s + 3) + 1 := by
  unfold chainV; split_ifs with h1 h2
  · have := gadV_lt hs gin h1; omega
  · have := gadV_lt hs gin (k := i - (s + 3)) (by omega); omega
  · omega

omit gin in
theorem chainV_lo {i : ℕ} (hi : s + 3 ≤ i) : s + 3 ≤ chainV s g i := by
  unfold chainV; split_ifs <;> omega

include hs gin in
theorem chainV_hi {i : ℕ} (hi : i < s + 3) : chainV s g i < s + 3 := by
  unfold chainV; rw [if_pos hi]; exact gadV_lt hs gin hi

include hs gin ginj in
theorem chainV_inj {i i' : ℕ} (hi : i < 2 * (s + 3) + 1) (hi' : i' < 2 * (s + 3) + 1)
    (h : chainV s g i = chainV s g i') : i = i' := by
  have hb : ∀ {i i'}, i < s + 3 → s + 3 ≤ i' → chainV s g i ≠ chainV s g i' := by
    intro i i' h1 h2 e
    have := chainV_hi hs gin (g := g) h1; have := chainV_lo (g := g) h2; omega
  rcases Nat.lt_or_ge i (s + 3) with h1 | h1 <;> rcases Nat.lt_or_ge i' (s + 3) with h2 | h2
  · unfold chainV at h; rw [if_pos h1, if_pos h2] at h; exact gadV_inj hs gin ginj h1 h2 h
  · exact absurd h (hb h1 h2)
  · exact absurd h.symm (hb h2 h1)
  · rcases Nat.lt_or_ge i (2 * (s + 3)) with e1 | e1 <;>
      rcases Nat.lt_or_ge i' (2 * (s + 3)) with e2 | e2
    · rw [chainV_mid h1 e1, chainV_mid h2 e2] at h
      have := gadV_inj hs gin ginj (k := i - (s + 3)) (k' := i' - (s + 3)) (by omega) (by omega)
        (by omega)
      omega
    · rw [chainV_mid h1 e1, chainV_top e2] at h
      have := gadV_lt hs gin (g := g) (k := i - (s + 3)) (by omega); omega
    · rw [chainV_top e1, chainV_mid h2 e2] at h
      have := gadV_lt hs gin (g := g) (k := i' - (s + 3)) (by omega); omega
    · omega

end chain

theorem chainV_par {s : ℕ} {g : ℕ → ℕ} (hs : s % 2 = 1) (hg : ∀ i, g i % 2 = i % 2) (i : ℕ) :
    chainV s g i % 2 = i % 2 := by
  unfold chainV; split_ifs
  · exact gadV_par hs hg (by omega)
  · have := gadV_par hs hg (k := i - (s + 3)) (by omega); omega
  · rfl

theorem tau_par : ∀ d i, tau d i % 2 = i % 2
  | 0, _ => rfl
  | d + 1, i => chainV_par (ts_odd d) (tau_par d) i

theorem tau_lt : ∀ d, ∀ i < ts d, tau d i < ts d
  | 0, i, h => h
  | d + 1, i, h => chainV_lt (ts_odd d) (tau_lt d) h

theorem tau_inj : ∀ d, ∀ i < ts d, ∀ i' < ts d, tau d i = tau d i' → i = i'
  | 0, _, _, _, _, h => h
  | d + 1, _, h, _, h', e => chainV_inj (ts_odd d) (tau_lt d) (tau_inj d) h h' e

theorem tau_zero : ∀ d, tau d 0 = 0
  | 0 => rfl
  | d + 1 => by simp [tau, chainV, gadV]

theorem tau_last : ∀ d, tau d (ts d - 1) = ts d - 1
  | 0 => rfl
  | d + 1 => by
    show chainV (ts d) (tau d) (2 * (ts d + 3) + 1 - 1) = 2 * (ts d + 3) + 1 - 1
    unfold chainV; rw [if_neg (by omega), if_neg (by omega)]

/-! ### Two-piece chains fit -/

/-- Ch(g, g; ε) at offset q, interiors g of size s. -/
def cpieces (q s : ℕ) (g : ℕ → ℕ) (eps : Bool) : Pieces := ⟨q, 2, fun _ => s, fun _ => g, eps⟩

theorem cp_offs0 (q s g eps) : (cpieces q s g eps).offs 0 = q := Pieces.offs_zero _
theorem cp_offs1 (q s g eps) : (cpieces q s g eps).offs 1 = q + (s + 3) := by
  rw [Pieces.offs_succ, Pieces.offs_zero]; simp [cpieces]; omega
theorem cp_offs2 (q s g eps) : (cpieces q s g eps).offs 2 = q + 2 * (s + 3) := by
  rw [Pieces.offs_succ, cp_offs1]; simp [cpieces]; omega

theorem gadV_mid {r : ℕ} {g : ℕ → ℕ} {k : ℕ} (h1 : 2 ≤ k) (h2 : k ≤ r + 1) :
    gadV r g k = g (k - 2) + 2 := by
  unfold gadV; rw [if_neg (by omega), if_neg (by omega), if_pos h2]

theorem fits_chain {f : ℕ → ℕ} {q s : ℕ} {g : ℕ → ℕ} {eps : Bool} (hq : q % 2 = 0) (hs : s % 2 = 1)
    (gin : ∀ i < s, g i < s) (ginj : ∀ i < s, ∀ i' < s, g i = g i' → i = i') (g0 : g 0 = 0)
    (glast : g (s - 1) = s - 1)
    (hf : ∀ i < 2 * (s + 3) + (if eps then 1 else 0), f (q + i) = q + chainV s g i) :
    Fits f (cpieces q s g eps) where
  peven := hq
  rodd := fun _ _ => hs
  gin := fun _ _ => gin
  ginj := fun _ _ => ginj
  g0 := fun _ _ => g0
  glast := fun _ _ => glast
  hf := by
    intro j hj k hk
    change k < s + 3 at hk
    change f (Pieces.offs _ j + k) = Pieces.offs _ j + gadV s g k
    rcases (show j = 0 ∨ j = 1 by change j < 2 at hj; omega) with rfl | rfl
    · rw [cp_offs0, hf k (by omega), chainV_low hk]
    · rw [cp_offs1, show q + (s + 3) + k = q + (s + 3 + k) by omega, hf _ (by omega),
        chainV_mid (by omega) (by omega), Nat.add_sub_cancel_left]
      omega
  heps := by
    intro he
    change eps = true at he
    change f (Pieces.offs _ 2) = Pieces.offs _ 2
    rw [cp_offs2, hf _ (by rw [he]; simp), chainV_top le_rfl]

/-! ### The induction on the tower -/

/-- The values of f on [q, q + ts d) are those of τ_d shifted by q. -/
def Shape (f : ℕ → ℕ) (d q : ℕ) : Prop := ∀ i < ts d, f (q + i) = q + tau d i

theorem BoundR.mono {A : ℕ → ℕ → Prop} {S : Finset ℕ} {R R' : ℕ} (h : BoundR A S R) (hle : R ≤ R') :
    BoundR A S R' := fun l h1 h2 h3 => (h l h1 h2 h3).trans hle

theorem BoundL.mono {A : ℕ → ℕ → Prop} {S : Finset ℕ} {c w L L' : ℕ} (h : BoundL A S c w L)
    (hle : L ≤ L') : BoundL A S c w L' := fun l h1 h2 h3 h4 => (h l h1 h2 h3 h4).trans hle

theorem BoundM.mono {A : ℕ → ℕ → Prop} {S : Finset ℕ} {c w M M' : ℕ} (h : BoundM A S c w M)
    (hle : M ≤ M') : BoundM A S c w M' :=
  fun l₁ l₂ a b c' d e f' g' h' i => (h l₁ l₂ a b c' d e f' g' h' i).trans hle

theorem length_le_card {l : List ℕ} {S : Finset ℕ} (hnd : l.Nodup) (h : ∀ x ∈ l, x ∈ S) :
    l.length ≤ S.card := by
  rw [← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_card (fun x hx => h x (List.mem_toFinset.1 hx))

theorem mem_of_isEnd {x : ℕ} {l : List ℕ} (h : IsEnd x l) : x ∈ l := by
  rcases h with h | h
  · exact List.mem_of_mem_head? h
  · exact List.mem_of_mem_getLast? h

/-- **Induction on the tower** (NEST §6 via Theorem N): on the block of τ_d, ρ ≤ 14d + 1 (= NEST's bound on
E(τ_d)), L ≤ 7d + 1, M₂ ≤ 14d, for directed simple paths of `Arc f`. -/
theorem tower_bounds : ∀ (d : ℕ) (f : ℕ → ℕ) (q : ℕ), q % 2 = 0 → Shape f d q →
    BoundR (Arc f) (Finset.Ico q (q + ts d)) (14 * d + 1) ∧
    BoundL (Arc f) (Finset.Ico q (q + ts d)) q (q + ts d - 1) (7 * d + 1) ∧
    BoundM (Arc f) (Finset.Ico q (q + ts d)) q (q + ts d - 1) (14 * d)
  | 0, f, q, _, _ => by
    have hc : (Finset.Ico q (q + ts 0)).card = 1 := by simp [ts]
    refine ⟨fun l h1 _ h3 => ?_, fun l h1 _ h3 _ => ?_, fun l₁ l₂ _ _ _ _ _ _ hd e1 e2 => ?_⟩
    · have := length_le_card h1 h3; omega
    · have := length_le_card h1 h3; omega
    · exfalso
      have m1 := mem_of_isEnd e1
      have m2 := mem_of_isEnd e2
      rw [show q + ts 0 - 1 = q by simp [ts]] at m2
      exact hd q m1 m2
  | d + 1, f, q, hq, hS => by
    set P := cpieces q (ts d) (tau d) true
    have hF : Fits f P := fits_chain hq (ts_odd d) (tau_lt d) (tau_inj d) (tau_zero d) (tau_last d)
      (fun i hi => hS i (by show i < 2 * (ts d + 3) + 1; simpa using hi))
    have hC := isChain_of_fits hF
    have IH : ∀ j < P.toData.K, BoundR (Arc f) (P.toData.I j) (14 * d + 1) ∧
        BoundL (Arc f) (P.toData.I j) (P.toData.c j) (P.toData.w j) (7 * d + 1) ∧
        BoundM (Arc f) (P.toData.I j) (P.toData.c j) (P.toData.w j) (14 * d) := by
      intro j hj
      have he := offs_even hF j (le_of_lt hj)
      have hsh : Shape f d (P.offs j + 2) := by
        intro i hi
        have := hF.hf j hj (i + 2) (by change i + 2 < ts d + 3; omega)
        change f (P.offs j + (i + 2)) = P.offs j + gadV (ts d) (tau d) (i + 2) at this
        rw [gadV_mid (by omega) (by omega), show P.offs j + (i + 2) = P.offs j + 2 + i by omega,
          Nat.add_sub_cancel] at this
        rw [this]; omega
      have := tower_bounds d f _ (by omega) hsh
      have hw : P.toData.w j = P.offs j + 2 + ts d - 1 := by
        show P.offs j + ts d + 1 = _; omega
      rw [hw]; exact this
    have hR := chainR hC (fun j hj => (IH j hj).1) (fun j hj => (IH j hj).2.1)
      (fun j hj => (IH j hj).2.2)
    have hL := chainL hC (fun j hj => (IH j hj).2.1)
    have hM := chainM hC (fun j hj => (IH j hj).2.1)
    have hX : P.toData.X = Finset.Ico q (q + ts (d + 1)) := by
      show Finset.Ico q (P.offs 2 + if true = true then 1 else 0) = _
      rw [cp_offs2]; simp only [ts, if_true, Nat.add_assoc]
    have hz0 : P.toData.z 0 = q := cp_offs0 _ _ _ _
    have hzK : P.toData.z P.toData.K = q + ts (d + 1) - 1 := by
      show P.offs 2 = _; rw [cp_offs2]; simp only [ts]; omega
    have hK : P.toData.K = 2 := rfl
    rw [hX, hK] at hR
    rw [hX, hz0, hzK, hK] at hL hM
    refine ⟨hR.mono (by omega), hL.mono (by omega), hM.mono (by omega)⟩

/-- The interiors of a chain Ch(τ_e, τ_e; ε) whose values fit, given the bounds for τ_e. -/
theorem interior_bounds {f : ℕ → ℕ} {q e : ℕ} {eps : Bool} (hF : Fits f (cpieces q (ts e) (tau e) eps))
    (H : ∀ q', q' % 2 = 0 → Shape f e q' →
      BoundR (Arc f) (Finset.Ico q' (q' + ts e)) (14 * e + 1) ∧
      BoundL (Arc f) (Finset.Ico q' (q' + ts e)) q' (q' + ts e - 1) (7 * e + 1) ∧
      BoundM (Arc f) (Finset.Ico q' (q' + ts e)) q' (q' + ts e - 1) (14 * e)) :
    ∀ j < (cpieces q (ts e) (tau e) eps).toData.K,
      BoundR (Arc f) ((cpieces q (ts e) (tau e) eps).toData.I j) (14 * e + 1) ∧
      BoundL (Arc f) ((cpieces q (ts e) (tau e) eps).toData.I j) ((cpieces q (ts e) (tau e) eps).toData.c j)
        ((cpieces q (ts e) (tau e) eps).toData.w j) (7 * e + 1) ∧
      BoundM (Arc f) ((cpieces q (ts e) (tau e) eps).toData.I j) ((cpieces q (ts e) (tau e) eps).toData.c j)
        ((cpieces q (ts e) (tau e) eps).toData.w j) (14 * e) := by
  set P := cpieces q (ts e) (tau e) eps
  intro j hj
  have he := offs_even hF j (le_of_lt hj)
  have hsh : Shape f e (P.offs j + 2) := by
    intro i hi
    have := hF.hf j hj (i + 2) (by change i + 2 < ts e + 3; omega)
    change f (P.offs j + (i + 2)) = P.offs j + gadV (ts e) (tau e) (i + 2) at this
    rw [gadV_mid (by omega) (by omega), show P.offs j + (i + 2) = P.offs j + 2 + i by omega,
      Nat.add_sub_cancel] at this
    rw [this]; omega
  have := H _ (by omega) hsh
  have hw : P.toData.w j = P.offs j + 2 + ts e - 1 := by
    show P.offs j + ts e + 1 = _; omega
  rw [hw]; exact this

/-- A function that is injective on [0, n) and maps it into itself is a permutation of `Fin n`. -/
theorem perm_of_fun (n : ℕ) (f : ℕ → ℕ) (hlt : ∀ i < n, f i < n)
    (hinj : ∀ i < n, ∀ i' < n, f i = f i' → i = i') :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, (σ i).val = f i.val := by
  let F : Fin n → Fin n := fun i => ⟨f i.val, hlt _ i.2⟩
  have hF : Function.Injective F := fun i i' h =>
    Fin.ext (hinj _ i.2 _ i'.2 (congrArg Fin.val h))
  exact ⟨Equiv.ofBijective F (Finite.injective_iff_bijective.1 hF), fun _ => rfl⟩

/-- C_{e+1} = Ch(τ_e, τ_e; 0), of size 2 (ts e + 3), has ρ ≤ 14e + 11. -/
theorem tower_C (e : ℕ) : ∃ σ : Equiv.Perm (Fin (2 * (ts e + 3))), rho σ ≤ 14 * e + 11 := by
  have hs := ts_odd e
  have hlt : ∀ i < 2 * (ts e + 3), chainV (ts e) (tau e) i < 2 * (ts e + 3) := by
    intro i hi
    rcases Nat.lt_or_ge i (ts e + 3) with h | h
    · have := chainV_hi hs (tau_lt e) (g := tau e) h; omega
    · rw [chainV_mid h hi]
      have := gadV_lt hs (tau_lt e) (g := tau e) (k := i - (ts e + 3)) (by omega); omega
  obtain ⟨σ, hσ⟩ := perm_of_fun _ _ hlt
    (fun i hi i' hi' h => chainV_inj hs (tau_lt e) (tau_inj e) (by omega) (by omega) h)
  have hF : Fits (chainV (ts e) (tau e)) (cpieces 0 (ts e) (tau e) false) :=
    fits_chain rfl hs (tau_lt e) (tau_inj e) (tau_zero e) (tau_last e) (fun i _ => by simp)
  have hC := isChain_of_fits hF
  have IH := interior_bounds hF (fun q' h1 h2 => tower_bounds e _ q' h1 h2)
  have hR := chainR hC (fun j hj => (IH j hj).1) (fun j hj => (IH j hj).2.1)
    (fun j hj => (IH j hj).2.2)
  have hX : (cpieces 0 (ts e) (tau e) false).toData.X = Finset.range (2 * (ts e + 3)) := by
    show Finset.Ico 0 (Pieces.offs _ 2 + if false = true then 1 else 0) = _
    rw [cp_offs2, Finset.range_eq_Ico]; simp
  have hK : (cpieces 0 (ts e) (tau e) false).toData.K = 2 := rfl
  rw [hX, hK] at hR
  have := rho_le_of_bound σ _ hσ (chainV_par hs (tau_par e)) hR
  exact ⟨σ, by omega⟩

/-- **Stage 4 (NEST §6, the binary tower)**: for every d ≥ 1 there is a permutation of size n = 2^{d+3} − 8
(namely C_d) with ρ ≤ 14d − 3. -/
theorem tower_upper (d : ℕ) (hd : 1 ≤ d) :
    ∃ σ : Equiv.Perm (Fin (2 ^ (d + 3) - 8)), rho σ ≤ 14 * d - 3 := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have h : 2 ^ (e + 1 + 3) - 8 = 2 * (ts e + 3) := by
    have := ts_pow e
    rw [show e + 1 + 3 = (e + 3) + 1 by omega, Nat.pow_succ]; omega
  rw [h]
  obtain ⟨σ, hσ⟩ := tower_C e
  exact ⟨σ, by omega⟩

end RhoMin
