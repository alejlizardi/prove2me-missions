import Definitions.Def_RhoMinK_Basic
import Definitions.Def_RhoMinK_Block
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

/-- A PC path of the adjacency `A`. -/
def GPC (A : Fin k → V → V → Prop) (l : List V) : Prop := l.Nodup ∧ GAlt A none l

theorem kalt_iff {n : ℕ} (H : Fin k → Equiv.Perm (Fin n)) :
    ∀ (p : Option (Fin k)) (l : List (Fin n)), KAlt H p l ↔ GAlt (KAdj H) p l
  | _, [] => Iff.rfl
  | _, [_] => Iff.rfl
  | p, u :: v :: l => by
    simp only [KAlt, GAlt]
    exact exists_congr fun c => and_congr Iff.rfl (and_congr Iff.rfl (kalt_iff H _ _))

theorem iskpc_iff {n : ℕ} (H : Fin k → Equiv.Perm (Fin n)) (l : List (Fin n)) :
    IsKPC H l ↔ GPC (KAdj H) l := by
  unfold IsKPC GPC; rw [kalt_iff]

theorem galt_map {A : Fin k → V → V → Prop} {B : Fin k → W → W → Prop} (f : V → W)
    (hf : ∀ c x y, A c x y → B c (f x) (f y)) :
    ∀ (p : Option (Fin k)) (l : List V), GAlt A p l → GAlt B p (l.map f)
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, _ :: _ :: _, ⟨c, hp, hc, h⟩ => ⟨c, hp, hf _ _ _ hc, galt_map f hf _ _ h⟩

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

end Gen
end RhoMinK

-- from RhoMinK.Rows.Q_RM_K_8.Blocks
namespace RhoMinK
namespace DK
variable {k : ℕ}
theorem mem_path {B : Blk k} (hB : IsBlock B) (c : Fin k) {x : ℕ} : x ∈ B.path c ↔ x < B.size := by
  rw [(hB.2 c).1.mem_iff, List.mem_range]

end DK
end RhoMinK

-- from RhoMinK.Rows.Q_RM_K_8.Tk
namespace RhoMinK
namespace DK
variable {k : ℕ}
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

/-- A block with ρ ≤ `ρ` gives `ρ_min^{(k)}(|B|) ≤ ρ`. -/
theorem rhoMinK_le_blk {B : Blk k} (hB : IsBlock B) {ρ : ℕ} (hρ : RhoLe B ρ) :
    rhoMinK k B.size ≤ ρ := by
  refine (rhoMinK_le' (posE hB)).trans (rhoK_le' fun l hl => ?_)
  rw [iskpc_iff] at hl
  have := hρ (l.map Fin.val) ⟨hl.1.map Fin.val_injective,
    (nalt_iff _ _ _).2 (galt_map Fin.val (fun c x y h => kadj_posE hB h) none l hl.2)⟩
  simpa using this

end DK
end RhoMinK

open RhoMinK in
theorem solution (k : ℕ) (B : Blk k) (hB : IsBlock B) (ρ : ℕ) (hρ : RhoLe B ρ) :
    rhoMinK k B.size ≤ ρ :=
  DK.rhoMinK_le_blk hB hρ
