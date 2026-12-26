import Definitions.Def_RhoMinK_Basic
import Definitions.Def_RhoMinK_Block
import Definitions.Def_RhoMinK_Door
import Theorems.Thm_RhoMinK_doorK_isDoor
import Theorems.Thm_RhoMinK_inT_bounds
import Theorems.Thm_RhoMinK_rhoMinK_le_of_rhoLe
import Theorems.Thm_RhoMinK_series_bounds
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

-- from RhoMinK.Support.GPath
namespace RhoMinK
variable {k : ℕ} {V W : Type*}
/-- `KAlt` for an arbitrary coloured adjacency `A`. -/
def GAlt (A : Fin k → V → V → Prop) : Option (Fin k) → List V → Prop
  | _, [] => True
  | _, [_] => True
  | p, u :: v :: l => ∃ c : Fin k, p ≠ some c ∧ A c u v ∧ GAlt A (some c) (v :: l)

theorem galt_chain {A : Fin k → V → V → Prop} :
    ∀ (p : Option (Fin k)) (l : List V), GAlt A p l → l.IsChain (fun u v => ∃ c, A c u v)
  | _, [], _ => List.IsChain.nil
  | _, [_], _ => List.IsChain.singleton _
  | _, _ :: _ :: _, ⟨c, _, hc, h⟩ => List.isChain_cons_cons.2 ⟨⟨c, hc⟩, galt_chain _ _ h⟩

end RhoMinK

-- from RhoMinK.Support.NPath
namespace RhoMinK
section Gen
variable {k : ℕ} {V : Type*}
theorem nalt_iff {j : ℕ} (A : Fin j → ℕ → ℕ → Prop) :
    ∀ (p : Option (Fin j)) (l : List ℕ), NAlt A p l ↔ GAlt A p l
  | _, [] => Iff.rfl
  | _, [_] => Iff.rfl
  | p, u :: v :: l => by
    simp only [NAlt, GAlt]
    exact exists_congr fun c => and_congr Iff.rfl (and_congr Iff.rfl (nalt_iff A _ _))

section Pairs
variable {α : Type*}
theorem pair_mem {a b : α} {l : List α} (h : [a, b] <:+: l) : a ∈ l ∧ b ∈ l :=
  ⟨h.subset (by simp), h.subset (by simp)⟩

end Pairs
end Gen
end RhoMinK

-- from RhoMinK.Rows.Q_RM_K_8.Blocks
namespace RhoMinK
namespace DK
variable {k : ℕ}
theorem len_le_of_lt {l : List ℕ} {N : ℕ} (hnd : l.Nodup) (h : ∀ x ∈ l, x < N) : l.length ≤ N := by
  have := (hnd.subperm (fun x hx => List.mem_range.2 (h x hx))).length_le
  simpa using this

theorem chain_rel {R : ℕ → ℕ → Prop} :
    ∀ {l : List ℕ}, l.IsChain R → 2 ≤ l.length → ∀ x ∈ l, ∃ y, R x y ∨ R y x
  | [], _, h, _, _ => by simp at h
  | [_], _, h, _, _ => by simp at h
  | [a, b], hc, _, x, hx => by
    rw [List.isChain_cons_cons] at hc
    simp at hx; rcases hx with rfl | rfl
    · exact ⟨b, Or.inl hc.1⟩
    · exact ⟨a, Or.inr hc.1⟩
  | a :: b :: c :: l, hc, _, x, hx => by
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, Or.inl hc.1⟩
    · exact chain_rel hc.2 (by simp) x hx

theorem mem_path {B : Blk k} (hB : IsBlock B) (c : Fin k) {x : ℕ} : x ∈ B.path c ↔ x < B.size := by
  rw [(hB.2 c).1.mem_iff, List.mem_range]

theorem ladj_mem {P : List ℕ} {a b : ℕ} (h : ladj P a b) : a ∈ P ∧ b ∈ P := by
  rcases h with h | h
  · exact pair_mem h
  · exact (pair_mem h).symm

theorem blkAdj_lt {B : Blk k} (hB : IsBlock B) {c : Fin k} {a b : ℕ} (h : blkAdj B c a b) :
    a < B.size ∧ b < B.size :=
  ⟨(mem_path hB c).1 (ladj_mem h).1, (mem_path hB c).1 (ladj_mem h).2⟩

/-- The vertices of a PC path with at least two vertices are vertices of the block. -/
theorem elems_lt {B : Blk k} (hB : IsBlock B) {p : Option (Fin k)} {l : List ℕ}
    (h : NAlt (blkAdj B) p l) (h2 : 2 ≤ l.length) : ∀ x ∈ l, x < B.size := by
  rw [nalt_iff] at h
  intro x hx
  obtain ⟨y, ⟨c, hc⟩ | ⟨c, hc⟩⟩ := chain_rel (galt_chain _ _ h) h2 x hx
  · exact (blkAdj_lt hB hc).1
  · exact (blkAdj_lt hB hc).2

/-- Every PC path of a block has at most `size` vertices. -/
theorem len_le_size {B : Blk k} (hB : IsBlock B) {p : Option (Fin k)} {l : List ℕ} (hnd : l.Nodup)
    (h : NAlt (blkAdj B) p l) : l.length ≤ B.size := by
  by_cases h2 : 2 ≤ l.length
  · exact len_le_of_lt hnd (elems_lt hB h h2)
  · have := hB.1; omega

theorem isBlock_of {B : Blk k} (h2 : 2 ≤ B.size) (hnd : ∀ c, (B.path c).Nodup)
    (hmem : ∀ c x, x ∈ B.path c ↔ x < B.size) (hh : ∀ c, (B.path c).head? = some 0)
    (hl : ∀ c, (B.path c).getLast? = some (B.size - 1)) : IsBlock B :=
  ⟨h2, fun c => ⟨(List.perm_ext_iff_of_nodup (hnd c) List.nodup_range).2 (fun x => by
    rw [hmem, List.mem_range]), hh c, hl c⟩⟩

theorem lle_mono {B : Blk k} {a b : ℕ} (h : LLe B a) (hab : a ≤ b) : LLe B b :=
  fun l h1 h2 => (h l h1 h2).trans hab

theorem rhole_mono {B : Blk k} {a b : ℕ} (h : RhoLe B a) (hab : a ≤ b) : RhoLe B b :=
  fun l h1 => (h l h1).trans hab

theorem size_bounds {B : Blk k} (hB : IsBlock B) :
    CPLe B B.size ∧ CLe B B.size ∧ LLe B B.size ∧ RhoLe B B.size :=
  ⟨fun _ h1 ⟨_, _, h2⟩ _ _ => len_le_size hB h1 h2, fun _ h _ _ => len_le_size hB h.1 h.2,
    fun _ h _ => len_le_size hB h.1 h.2, fun _ h => len_le_size hB h.1 h.2⟩

theorem series_size (B₁ B₂ : Blk k) : (series B₁ B₂).size = B₁.size + B₂.size - 1 := rfl

theorem series_isBlock {B₁ B₂ : Blk k} (h₁ : IsBlock B₁) (h₂ : IsBlock B₂) :
    IsBlock (series B₁ B₂) :=
  (RhoMinK.series_bounds k B₁ B₂ h₁ h₂).1

end DK
end RhoMinK

-- from RhoMinK.Rows.Q_RM_K_8.Bounds
namespace RhoMinK
namespace DK
variable {k : ℕ}
section Ser
variable {B₁ B₂ : Blk k} (h₁ : IsBlock B₁) (h₂ : IsBlock B₂)
include h₁ h₂
/-- **Lemma SER**, ρ. -/
theorem ser_rho {ρ₁ ρ₂ L₁ L₂ : ℕ} (hr₁ : RhoLe B₁ ρ₁) (hr₂ : RhoLe B₂ ρ₂) (hL₁ : LLe B₁ L₁)
    (hL₂ : LLe B₂ L₂) : RhoLe (series B₁ B₂) (max (max ρ₁ ρ₂) (L₁ + L₂ - 1)) :=
  (RhoMinK.series_bounds k B₁ B₂ h₁ h₂).2.2.2 ρ₁ ρ₂ L₁ L₂ hr₁ hr₂ hL₁ hL₂

end Ser
end DK
end RhoMinK

-- from RhoMinK.Rows.Q_RM_K_8.Dk
namespace RhoMinK
namespace DK
variable {k : ℕ}
/-- **The gadgets D_k**: for every `k ≥ 2`, D_k is a door gadget on `2^k + 1` vertices. -/
theorem doorK_door : ∀ k : ℕ, 2 ≤ k → IsDoor (doorK k) ∧ (doorK k).size = 2 ^ k + 1 :=
  fun k hk => RhoMinK.doorK_isDoor k hk

end DK
end RhoMinK

-- from RhoMinK.Rows.Q_RM_K_8.Tk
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

/-- **Proposition T_k** (from a door gadget `doorK k` of size `2^k + 1`). -/
theorem tk (hk : 3 ≤ k) (hD : IsDoor (doorK k)) (hsz : (doorK k).size = 2 ^ k + 1) :
    ∀ (B : Blk k) (h : ℕ), InT k B h → TInv B (2 ^ k + 1) h :=
  fun B h hB => RhoMinK.inT_bounds k hk B h hB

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

theorem rhoMinK_le' {n : ℕ} (H : Fin k → Equiv.Perm (Fin n)) : rhoMinK k n ≤ rhoK H :=
  Finset.inf'_le _ (Finset.mem_univ _)

theorem rhoMinK_le_n (n : ℕ) : rhoMinK k n ≤ n :=
  (rhoMinK_le' (fun _ => 1)).trans (Nat.findGreatest_le n)

/-- A block with ρ ≤ `ρ` gives `ρ_min^{(k)}(|B|) ≤ ρ`. -/
theorem rhoMinK_le_blk {B : Blk k} (hB : IsBlock B) {ρ : ℕ} (hρ : RhoLe B ρ) :
    rhoMinK k B.size ≤ ρ :=
  RhoMinK.rhoMinK_le_of_rhoLe k B hB ρ hρ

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

open RhoMinK in
theorem solution (k n : ℕ) (hk : 3 ≤ k) (hn : 2 ≤ n) (p q : ℕ)
    (hpq : n ^ q < 2 ^ p) : rhoMinK k n * q ≤ (12 * 2 ^ k - 4) * p := by
  have hD := DK.doorK_door k (by omega)
  exact DK.allk hk hD.1 hD.2 n hn p q hpq
