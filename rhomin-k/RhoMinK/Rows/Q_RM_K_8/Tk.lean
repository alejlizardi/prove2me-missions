/-
# Q-RM-K.8 — Proposition T_k and Theorem ALL-K (for a door gadget D_k given as a hypothesis)
-/
import RhoMinK.Rows.Q_RM_K_8.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace RhoMinK
namespace DK

variable {k : ℕ}

/-- The bounds of Proposition T_k at height `h` for a gadget of size `g`. -/
def TInv (B : Blk k) (g h : ℕ) : Prop :=
  IsBlock B ∧ CPLe B g ∧ CLe B (4 * g - 5) ∧ LLe B ((6 * g - 8) * h + 2) ∧
    RhoLe B (max 2 ((12 * g - 16) * h + 4 - g))

theorem tinv_mono {B : Blk k} {g h₁ h₂ : ℕ} (h : TInv B g h₁) (hle : h₁ ≤ h₂) : TInv B g h₂ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have m1 := Nat.mul_le_mul_left (6 * g - 8) hle
  have m2 := Nat.mul_le_mul_left (12 * g - 16) hle
  exact ⟨h1, h2, h3, lle_mono h4 (by omega), rhole_mono h5 (by omega)⟩

theorem E_isBlock : IsBlock (E k) :=
  isBlock_of (by simp [E]) (fun _ => by simp [E]) (fun _ x => by simp [E]; omega)
    (fun _ => rfl) (fun _ => rfl)

theorem tinv_E {g : ℕ} (hg : 2 ≤ g) : TInv (E k) g 0 := by
  obtain ⟨b1, b2, b3, b4⟩ := size_bounds (E_isBlock (k := k))
  have : (E k).size = 2 := rfl
  rw [this] at b1 b2 b3 b4
  exact ⟨E_isBlock, cple_mono b1 hg, cle_mono b2 (by omega), lle_mono b3 (by simp),
    rhole_mono b4 (by omega)⟩

theorem tinv_node (hk : 3 ≤ k) {D B₁ B₂ : Blk k} (hD : IsDoor D) {g H : ℕ} (hg : D.size = g)
    (h₁ : TInv B₁ g H) (h₂ : TInv B₂ g H) : TInv (nodeN D B₁ B₂) g (H + 1) := by
  have g4 := hD.2.1
  rw [hg] at g4
  obtain ⟨b1, cp1, c1, L1, r1⟩ := h₁
  obtain ⟨b2, cp2, c2, L2, r2⟩ := h₂
  set X := (6 * g - 8) * H with hX
  have e1 : (12 * g - 16) * H = 2 * X := by rw [hX, ← mul_assoc]; congr 1; omega
  have e2 : (6 * g - 8) * (H + 1) = X + (6 * g - 8) := by rw [hX]; ring
  have e3 : (12 * g - 16) * (H + 1) = 2 * X + (12 * g - 16) := by rw [mul_add, e1]; ring
  rw [e1] at r1 r2
  -- T = D[B₂]
  have bT := subst_isBlock hD b2
  have cT := cle_mono (door_c hD b2 hk cp2) (show max D.size (D.size - 2 + g) ≤ 2 * g - 2 by omega)
  have LT := nest_L hD b2 L2 (by omega)
  have rT := nest_rho hD b2 L2 (by omega) r2
  -- S = B₁ · T
  have bS := series_isBlock b1 bT
  have cpS := cple_mono (ser_cp b1 bT cp1 cT) (show g + (2 * g - 2) - 1 ≤ 3 * g - 3 by omega)
  have LS := lle_mono (ser_L b1 bT c1 cT L1 LT) (show max (max (X + 2) (X + 2 + D.size - 1))
    (max (4 * g - 5 + (X + 2 + D.size - 1) - 1) (2 * g - 2 + (X + 2) - 1)) ≤ X + 5 * g - 5 by omega)
  have rS := rhole_mono (ser_rho b1 bT r1 rT L1 LT) (show max (max (max 2 (2 * X + 4 - g))
    (max (max 2 (2 * X + 4 - g)) (2 * (X + 2) + D.size - 2))) (X + 2 + (X + 2 + D.size - 1) - 1)
    ≤ max 2 (2 * X + 4 - g) ⊔ (2 * X + g + 2) by omega)
  -- B = D[S]
  refine ⟨subst_isBlock hD bS, hg ▸ door_cp hD bS hk, ?_, ?_, ?_⟩
  · exact cle_mono (door_c hD bS hk cpS) (by omega)
  · rw [e2]; exact lle_mono (nest_L hD bS LS (by omega)) (by omega)
  · rw [e3]; exact rhole_mono (nest_rho hD bS LS (by omega) rS) (by omega)

/-- **Proposition T_k** (from a door gadget `doorK k` of size `2^k + 1`). -/
theorem tk (hk : 3 ≤ k) (hD : IsDoor (doorK k)) (hsz : (doorK k).size = 2 ^ k + 1) :
    ∀ (B : Blk k) (h : ℕ), InT k B h → TInv B (2 ^ k + 1) h := by
  intro B h hB
  induction hB with
  | leaf => exact tinv_E (by have := Nat.one_le_two_pow (n := k); omega)
  | node _ _ ih₁ ih₂ =>
    exact tinv_node hk hD hsz (tinv_mono ih₁ (le_max_left _ _)) (tinv_mono ih₂ (le_max_right _ _))

/-! ### Members of every size, and the tripled path -/

theorem nodeN_size (D B₁ B₂ : Blk k) :
    (nodeN D B₁ B₂).size = D.size + (B₁.size + (D.size + B₂.size - 2) - 1) - 2 := rfl

/-- For every `j < 2^h` a member of 𝒯_k of height at most `h` with `a·j + 2` vertices,
`a = 2|D_k| − 3`. -/
theorem tree (hg : 2 ≤ (doorK k).size) :
    ∀ h j : ℕ, j < 2 ^ h → ∃ B h', InT k B h' ∧ h' ≤ h ∧
      B.size = (2 * (doorK k).size - 3) * j + 2 := by
  intro h
  induction h with
  | zero => intro j hj; exact ⟨E k, 0, InT.leaf, le_rfl, by simp at hj; subst hj; rfl⟩
  | succ h ih =>
    intro j hj
    by_cases j0 : j = 0
    · subst j0; exact ⟨E k, 0, InT.leaf, by omega, rfl⟩
    rw [pow_succ] at hj
    obtain ⟨B₁, h₁, i₁, l₁, s₁⟩ := ih ((j - 1) / 2) (by omega)
    obtain ⟨B₂, h₂, i₂, l₂, s₂⟩ := ih (j - 1 - (j - 1) / 2) (by omega)
    refine ⟨_, _, InT.node i₁ i₂, by omega, ?_⟩
    rw [nodeN_size, s₁, s₂]
    set a := 2 * (doorK k).size - 3
    have hj : j = (j - 1) / 2 + (j - 1 - (j - 1) / 2) + 1 := by omega
    have : a * j = a * ((j - 1) / 2) + a * (j - 1 - (j - 1) / 2) + a := by
      conv_lhs => rw [hj]
      ring
    omega

/-- The tripled path on `r + 1` vertices. -/
def Pblk (k r : ℕ) : Blk k := ⟨r + 1, fun _ => List.range (r + 1)⟩

theorem Pblk_isBlock {r : ℕ} (hr : 1 ≤ r) : IsBlock (Pblk k r) :=
  isBlock_of (by simp [Pblk]; omega) (fun _ => List.nodup_range) (fun _ x => by simp [Pblk])
    (fun _ => by simp [Pblk, List.head?_range]) (fun _ => by simp [Pblk, List.getLast?_range])

/-! ### From a block to `Fin n` permutations -/

theorem infix_of_idx {l : List ℕ} {i : ℕ} (h : i + 1 < l.length) :
    [l[i], l[i + 1]] <:+: l := by
  refine ⟨l.take i, l.drop (i + 2), ?_⟩
  conv_rhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega)]
  simp

/-- Colour `c` of a block as a permutation of `Fin n` (vertex ↦ position). -/
noncomputable def posE {B : Blk k} (hB : IsBlock B) (c : Fin k) : Equiv.Perm (Fin B.size) :=
  have hlen : (B.path c).length = B.size := by
    rw [(hB.2 c).1.length_eq, List.length_range]
  let f : Fin B.size → Fin B.size := fun x =>
    ⟨(B.path c).idxOf x.val, by
      have := List.idxOf_lt_length_iff.2 ((mem_path hB c).2 x.2); omega⟩
  have hf : Function.Injective f := by
    intro x y e
    simp only [f, Fin.mk.injEq] at e
    exact Fin.ext ((List.idxOf_inj ((mem_path hB c).2 x.2)).1 e)
  Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.1 hf⟩

theorem posE_val {B : Blk k} (hB : IsBlock B) (c : Fin k) (x : Fin B.size) :
    (posE hB c x).val = (B.path c).idxOf x.val := rfl

theorem kadj_posE {B : Blk k} (hB : IsBlock B) {c : Fin k} {x y : Fin B.size}
    (h : KAdj (posE hB) c x y) : blkAdj B c x.val y.val := by
  have hx := List.idxOf_lt_length_iff.2 ((mem_path hB c).2 x.2)
  have hy := List.idxOf_lt_length_iff.2 ((mem_path hB c).2 y.2)
  unfold KAdj at h
  rw [posE_val, posE_val] at h
  rcases h with h | h
  · left
    have := infix_of_idx (l := B.path c) (i := (B.path c).idxOf x.val) (by omega)
    simp only [List.getElem_idxOf] at this
    have e : (B.path c)[(B.path c).idxOf ↑x + 1] = y.val := by
      simp only [h, List.getElem_idxOf]
    rwa [e] at this
  · right
    have := infix_of_idx (l := B.path c) (i := (B.path c).idxOf y.val) (by omega)
    simp only [List.getElem_idxOf] at this
    have e : (B.path c)[(B.path c).idxOf ↑y + 1] = x.val := by
      simp only [h, List.getElem_idxOf]
    rwa [e] at this

theorem rhoK_le' {n ρ : ℕ} {H : Fin k → Equiv.Perm (Fin n)} (h : ∀ l, IsKPC H l → l.length ≤ ρ) :
    rhoK H ≤ ρ := by
  by_cases h0 : rhoK H = 0
  · rw [h0]; exact Nat.zero_le _
  · obtain ⟨f, hf⟩ := Nat.findGreatest_of_ne_zero rfl h0
    have := h _ hf
    rwa [List.length_ofFn] at this

theorem rhoMinK_le' {n : ℕ} (H : Fin k → Equiv.Perm (Fin n)) : rhoMinK k n ≤ rhoK H :=
  Finset.inf'_le _ (Finset.mem_univ _)

theorem rhoMinK_le_n (n : ℕ) : rhoMinK k n ≤ n :=
  (rhoMinK_le' (fun _ => 1)).trans (Nat.findGreatest_le n)

/-- A block with ρ ≤ `ρ` gives `ρ_min^{(k)}(|B|) ≤ ρ`. -/
theorem rhoMinK_le_blk {B : Blk k} (hB : IsBlock B) {ρ : ℕ} (hρ : RhoLe B ρ) :
    rhoMinK k B.size ≤ ρ := by
  refine (rhoMinK_le' (posE hB)).trans (rhoK_le' fun l hl => ?_)
  rw [iskpc_iff] at hl
  have := hρ (l.map Fin.val) ⟨hl.1.map Fin.val_injective,
    (nalt_iff _ _ _).2 (galt_map Fin.val (fun c x y h => kadj_posE hB h) none l hl.2)⟩
  simpa using this

/-! ### Theorem ALL-K -/

theorem allk (hk : 3 ≤ k) (hD : IsDoor (doorK k)) (hsz : (doorK k).size = 2 ^ k + 1)
    (n : ℕ) (hn : 2 ≤ n) (p q : ℕ) (hpq : n ^ q < 2 ^ p) :
    rhoMinK k n * q ≤ (12 * 2 ^ k - 4) * p := by
  have hqp : q < p := by
    have : 2 ^ q < 2 ^ p := lt_of_le_of_lt (Nat.pow_le_pow_left hn q) hpq
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  have h8 : 8 ≤ 2 ^ k := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  set g := 2 ^ k + 1 with hgdef
  have hlam : 12 * 2 ^ k - 4 = 12 * g - 16 := by omega
  rw [hlam]
  set a := 2 * g - 3 with ha
  have ha' : a = 2 * (doorK k).size - 3 := by rw [hsz]
  obtain ⟨j, hjd⟩ : ∃ j, (n - 2) / a = j := ⟨_, rfl⟩
  obtain ⟨r, hrd⟩ : ∃ r, (n - 2) % a = r := ⟨_, rfl⟩
  have hnj : n = a * j + 2 + r := by
    have := Nat.div_add_mod (n - 2) a; rw [hjd, hrd] at this; omega
  have hra : r < a := hrd ▸ Nat.mod_lt _ (by omega)
  by_cases hj : j = 0
  · -- n ≤ a + 1: ρ ≤ n
    have hna : n ≤ a + 1 := by rw [hj, Nat.mul_zero] at hnj; omega
    calc rhoMinK k n * q ≤ n * q := Nat.mul_le_mul_right _ (rhoMinK_le_n n)
      _ ≤ (12 * g - 16) * p := Nat.mul_le_mul (by omega) hqp.le
  · set h := Nat.log 2 j + 1 with hh
    have hj1 : 2 ^ (h - 1) ≤ j := by
      rw [show h - 1 = Nat.log 2 j by omega]; exact Nat.pow_log_le_self 2 hj
    have hj2 : j < 2 ^ h := Nat.lt_pow_succ_log_self (by norm_num) j
    obtain ⟨B, h', hBT, hle, hBs⟩ := tree (by rw [hsz]; omega) h j hj2
    rw [← ha'] at hBs
    obtain ⟨bB, -, -, LB, rB⟩ := tinv_mono (tk hk hD hsz B h' hBT) hle
    have h1 : 1 ≤ h := by omega
    set X := (6 * g - 8) * h with hX
    have hX1 : 6 * g - 8 ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_right _ h1
    have e1 : (12 * g - 16) * h = 2 * X := by rw [hX, ← mul_assoc]; congr 1; omega
    rw [e1] at rB
    -- a system on n vertices with ρ ≤ (12g − 16) h
    have hρ : rhoMinK k n ≤ (12 * g - 16) * h := by
      rw [e1]
      by_cases hr : r = 0
      · have := rhoMinK_le_blk bB rB
        rw [hBs] at this
        rw [hnj, hr, Nat.add_zero]; omega
      · have bP := Pblk_isBlock (k := k) (r := r) (by omega)
        obtain ⟨-, -, LP, rP⟩ := size_bounds bP
        have := rhoMinK_le_blk (series_isBlock bB bP) (ser_rho bB bP rB rP LB LP)
        rw [series_size, hBs, show (Pblk k r).size = r + 1 from rfl] at this
        rw [hnj, show a * j + 2 + r = a * j + 2 + (r + 1) - 1 by omega]
        have hP : (Pblk k r).size = r + 1 := rfl
        rw [hP] at LP rP
        omega
    -- 2^h ≤ n
    have h2n : 2 ^ h ≤ n := by
      have : 2 ^ h = 2 * 2 ^ (h - 1) := by
        rw [← pow_succ']; congr 1
      have : 2 * j ≤ a * j := Nat.mul_le_mul_right _ (by omega)
      omega
    have hhq : h * q < p := by
      have : 2 ^ (h * q) < 2 ^ p := by
        rw [pow_mul]; exact lt_of_le_of_lt (Nat.pow_le_pow_left h2n q) hpq
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
    calc rhoMinK k n * q ≤ (12 * g - 16) * h * q := Nat.mul_le_mul_right _ hρ
      _ = (12 * g - 16) * (h * q) := by ring
      _ ≤ (12 * g - 16) * p := Nat.mul_le_mul_left _ hhq.le

end DK
end RhoMinK
