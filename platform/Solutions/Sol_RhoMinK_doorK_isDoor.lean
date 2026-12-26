import Definitions.Def_RhoMinK_Door
import Definitions.Def_RhoMinK_Block
import Theorems.Thm_RhoMinK_phi_isDoor
import Mathlib.Algebra.Group.Nat.Defs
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

end DK
end RhoMinK

-- from RhoMinK.Rows.Q_RM_K_8.Dk
namespace RhoMinK
namespace DK
variable {k : ℕ}
/-- **Proposition PHI**: Φ maps door gadgets with `k` colours to door gadgets with `k + 1`
colours, and |Φ(D)| = 2|D| − 1. -/
theorem phi_door {D : Blk k} (hD : IsDoor D) : IsDoor (phi D) ∧ (phi D).size = 2 * D.size - 1 :=
  RhoMinK.phi_isDoor k D hD

/-- All duplicate-free lists of at most `n` entries taken from `avail`. -/
def ext (avail : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => [] :: avail.flatMap (fun a => (ext (avail.erase a) n).map (a :: ·))

theorem mem_ext : ∀ (n : ℕ) (avail l : List ℕ), l.Nodup → (∀ x ∈ l, x ∈ avail) →
    l.length ≤ n → l ∈ ext avail n
  | 0, _, l, _, _, hl => by
    have : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; simp [ext]
  | n + 1, avail, [], _, _, _ => by simp [ext]
  | n + 1, avail, a :: l, hnd, hin, hl => by
    simp only [ext, List.mem_cons, List.mem_flatMap, List.mem_map]
    right
    refine ⟨a, hin a (by simp), l, mem_ext n _ l hnd.of_cons (fun x hx => ?_) (by simp at hl; omega), rfl⟩
    have hxa : x ≠ a := fun e => (List.nodup_cons.1 hnd).1 (e ▸ hx)
    exact (List.mem_erase_of_ne hxa).2 (hin x (by simp [hx]))

theorem D2_check : ∀ t ∈ ext [1, 2, 3, 4] 4,
    NPC (plusAdj D2) (0 :: t) → (0 :: t).getLast? = some 4 → UsesEdge (0 :: t) 1 2 →
      [0, 1, 2] <+: (0 :: t) := by
  decide

theorem plus_lt {j : ℕ} {D : Blk j} (hB : IsBlock D) {c : Fin (j + 1)} {a b : ℕ}
    (h : plusAdj D c a b) : a < D.size ∧ b < D.size := by
  unfold plusAdj at h
  split_ifs at h with hc
  · exact blkAdj_lt hB h
  · exact blkAdj_lt hB h.1.choose_spec.2

theorem D2_isBlock : IsBlock D2 := by decide

theorem D2_G3 : G3 D2 := by
  intro l hl hh hlast hu
  obtain ⟨t, rfl⟩ : ∃ t, l = 0 :: t := by
    cases l with
    | nil => cases hh
    | cons z t => simp at hh; subst hh; exact ⟨t, rfl⟩
  have ht0 : t ≠ [] := by rintro rfl; simp [D2] at hlast
  have h2 : 2 ≤ (0 :: t).length := by
    obtain ⟨z, t', rfl⟩ := List.exists_cons_of_ne_nil ht0; simp
  have hch := galt_chain _ _ ((nalt_iff _ _ _).1 hl.2)
  have hlt : ∀ x ∈ 0 :: t, x < 5 := by
    intro x hx
    obtain ⟨y, ⟨c, hc⟩ | ⟨c, hc⟩⟩ := chain_rel hch h2 x hx
    · exact (plus_lt D2_isBlock hc).1
    · exact (plus_lt D2_isBlock hc).2
  refine D2_check t (mem_ext 4 _ t hl.1.of_cons (fun x hx => ?_) ?_) hl hlast hu
  · have h0 : x ≠ 0 := fun e => (List.nodup_cons.1 hl.1).1 (e ▸ hx)
    have := hlt x (by simp [hx])
    simp; omega
  · have := len_le_of_lt hl.1 hlt
    simp at this; omega

theorem D2_door : IsDoor D2 :=
  ⟨le_rfl, by decide, D2_isBlock, by decide, by decide, by decide, D2_G3⟩

/-- **The gadgets D_k**: for every `k ≥ 2`, D_k is a door gadget on `2^k + 1` vertices. -/
theorem doorK_door : ∀ k : ℕ, 2 ≤ k → IsDoor (doorK k) ∧ (doorK k).size = 2 ^ k + 1 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact ⟨D2_door, rfl⟩
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have e : doorK (m + 2 + 1) = phi (doorK (m + 2)) := rfl
    rw [e]
    obtain ⟨h1, h2⟩ := phi_door ih.1
    refine ⟨h1, ?_⟩
    rw [h2, ih.2, show 2 ^ (m + 2 + 1) = 2 * 2 ^ (m + 2) from pow_succ' 2 (m + 2)]
    have := Nat.one_le_two_pow (n := m + 2)
    omega

end DK
end RhoMinK

open RhoMinK in
theorem solution (k : ℕ) (hk : 2 ≤ k) : IsDoor (doorK k) ∧ (doorK k).size = 2 ^ k + 1 :=
  DK.doorK_door k hk
