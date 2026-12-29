import FMS1.Defs.RunningTime
import EveryCaterpillar.Defs.Cat
import EveryCaterpillar.Support.CatGraph
import EveryCaterpillar.Support.Copy
import EveryCaterpillar.Proofs.LemPath
import EveryCaterpillar.Proofs.LemS12
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace EveryCaterpillar

open SimpleGraph

/-- The caterpillar has `k + l 0 + ... + l (k-1)` vertices. -/
theorem card_catVert (k : ℕ) (l : ℕ → ℕ) :
    Fintype.card (CatVert k l) = k + ∑ i : Fin k, l i := by
  simp [CatVert]

/-- The edges of `S(1,2)`, in terms of the numbers of the vertices. -/
theorem s12_adj_iff_val (a b : Fin 5) : S12.Adj a b ↔
    (a.val = 0 ∧ b.val = 1 ∨ a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 2 ∨ a.val = 2 ∧ b.val = 0) ∨
    (a.val = 1 ∧ 3 ≤ b.val ∨ 3 ≤ a.val ∧ b.val = 1) := by
  fin_cases a <;> fin_cases b <;> simp [S12]

/-- A map from the caterpillar to a graph with as many vertices is an isomorphism if it is injective and
keeps edges and non-edges. -/
theorem nonempty_iso_of_injective {A B : Type*} [Fintype A] [Fintype B] {G : SimpleGraph A}
    {H : SimpleGraph B} (f : A → B) (hf : Function.Injective f)
    (hc : Fintype.card A = Fintype.card B) (h : ∀ a b, H.Adj (f a) (f b) ↔ G.Adj a b) :
    Nonempty (G ≃g H) :=
  ⟨⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hc⟩),
    fun {a b} => h a b⟩⟩

/-- With one leaf at each end of the spine and no others, the caterpillar is a path. -/
theorem cat_iso_path (k : ℕ) (l : ℕ → ℕ) (hk : 2 ≤ k)
    (hl : ∀ i < k, l i = if i = 0 ∨ i = k - 1 then 1 else 0)
    (hc : Fintype.card (CatVert k l) = k + 2) : Nonempty (Cat k l ≃g pathGraph (k + 2)) := by
  have hleaf : ∀ (i : Fin k) (m : Fin (l i)), (i.val = 0 ∨ i.val = k - 1) ∧ m.val = 0 := by
    intro i m
    have h1 := hl i i.isLt
    have h2 := m.isLt
    split_ifs at h1 with h
    · exact ⟨h, by omega⟩
    · omega
  let f : CatVert k l → Fin (k + 2) := fun v => match v with
    | .inl i => ⟨i.val + 1, by omega⟩
    | .inr x => ⟨if x.1.val = 0 then 0 else k + 1, by split <;> omega⟩
  have vi : ∀ i : Fin k, (f (.inl i)).val = i.val + 1 ∧ i.val < k := fun i => ⟨rfl, i.isLt⟩
  have vl : ∀ (i : Fin k) (m : Fin (l i)), (i.val = 0 ∧ (f (.inr ⟨i, m⟩)).val = 0) ∨
      (i.val = k - 1 ∧ i.val ≠ 0 ∧ (f (.inr ⟨i, m⟩)).val = k + 1) := by
    intro i m
    by_cases h : i.val = 0
    · exact Or.inl ⟨h, if_pos h⟩
    · exact Or.inr ⟨(hleaf i m).1.resolve_left h, h, if_neg h⟩
  refine nonempty_iso_of_injective f ?_ (by simpa using hc) ?_
  · rintro (i | ⟨i, m⟩) (j | ⟨j, n⟩) h <;> have h := congrArg Fin.val h <;>
      simp only [f] at h
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · have := i.isLt
      split_ifs at h <;> omega
    · have := j.isLt
      split_ifs at h <;> omega
    · have h1 := hleaf i m
      have h2 := hleaf j n
      obtain rfl : i = j := Fin.ext (by split_ifs at h <;> omega)
      obtain rfl : m = n := Fin.ext (by omega)
      rfl
  · rintro (i | ⟨i, m⟩) (j | ⟨j, n⟩) <;> rw [pathGraph_adj]
    · rw [cat_adj_spine]
      have a1 := vi i
      have a2 := vi j
      omega
    · rw [cat_adj_leaf, Fin.ext_iff]
      have a1 := vi i
      have a2 := vl j n
      show _ ↔ j.val = i.val
      omega
    · rw [cat_leaf_adj, Fin.ext_iff]
      have a1 := vl i m
      have a2 := vi j
      show _ ↔ i.val = j.val
      omega
    · refine iff_of_false ?_ (cat_leaf_leaf _ _)
      have a1 := vl i m
      have a2 := vl j n
      omega

/-- With one leaf at the end `e` of a spine with two vertices and two leaves at the other end, the
caterpillar is `S(1,2)`. -/
theorem cat_iso_s12 (l : ℕ → ℕ) (e : ℕ) (hl : ∀ i < 2, l i = if i = e then 1 else 2) (he : e < 2)
    (hc : Fintype.card (CatVert 2 l) = 5) : Nonempty (Cat 2 l ≃g S12) := by
  have hleaf : ∀ (i : Fin 2) (m : Fin (l i)), m.val < 2 ∧ (i.val = e → m.val = 0) := by
    intro i m
    have h1 := hl i i.isLt
    have h2 := m.isLt
    split_ifs at h1 with h
    · exact ⟨by omega, fun _ => by omega⟩
    · exact ⟨by omega, fun h' => absurd h' h⟩
  let f : CatVert 2 l → Fin 5 := fun v => match v with
    | .inl i => ⟨if i.val = e then 0 else 1, by split <;> omega⟩
    | .inr x => ⟨if x.1.val = e then 2 else 3 + x.2.val, by
        have := (hleaf x.1 x.2).1
        split <;> omega⟩
  have vi : ∀ i : Fin 2, i.val < 2 ∧ ((i.val = e ∧ (f (.inl i)).val = 0) ∨
      (i.val ≠ e ∧ (f (.inl i)).val = 1)) := by
    intro i
    by_cases h : i.val = e
    · exact ⟨i.isLt, Or.inl ⟨h, if_pos h⟩⟩
    · exact ⟨i.isLt, Or.inr ⟨h, if_neg h⟩⟩
  have vl : ∀ (i : Fin 2) (m : Fin (l i)), i.val < 2 ∧ ((i.val = e ∧ (f (.inr ⟨i, m⟩)).val = 2) ∨
      (i.val ≠ e ∧ (f (.inr ⟨i, m⟩)).val = 3 + m.val)) := by
    intro i m
    by_cases h : i.val = e
    · exact ⟨i.isLt, Or.inl ⟨h, if_pos h⟩⟩
    · exact ⟨i.isLt, Or.inr ⟨h, if_neg h⟩⟩
  refine nonempty_iso_of_injective f ?_ (by simpa using hc) ?_
  · rintro (i | ⟨i, m⟩) (j | ⟨j, n⟩) h <;> have h := congrArg Fin.val h <;>
      simp only [f] at h
    · exact congrArg Sum.inl (Fin.ext (by split_ifs at h <;> omega))
    · split_ifs at h <;> omega
    · split_ifs at h <;> omega
    · have h1 := hleaf i m
      have h2 := hleaf j n
      obtain rfl : i = j := Fin.ext (by split_ifs at h <;> omega)
      obtain rfl : m = n := Fin.ext (by split_ifs at h <;> omega)
      rfl
  · rintro (i | ⟨i, m⟩) (j | ⟨j, n⟩) <;> rw [s12_adj_iff_val]
    · rw [cat_adj_spine]
      have a1 := vi i
      have a2 := vi j
      omega
    · rw [cat_adj_leaf, Fin.ext_iff]
      have a1 := vi i
      have a2 := vl j n
      show _ ↔ j.val = i.val
      omega
    · rw [cat_leaf_adj, Fin.ext_iff]
      have a1 := vl i m
      have a2 := vi j
      show _ ↔ i.val = j.val
      omega
    · refine iff_of_false ?_ (cat_leaf_leaf _ _)
      have a1 := vl i m
      have a2 := vl j n
      omega

/-- The small caterpillars that the general bound misses. Let the first and the last of the `k ≥ 2` spine
vertices have a leaf, and let `Cat k l` have 5 vertices with `k = 2` (the double star `S(1,2)`), or
`k + 2` vertices with `k ≤ 4` (the paths on 4, 5 and 6 vertices). Then for `n ≥ 7` its process on any
graph with `n` vertices stops within 3 rounds. -/
theorem lem_cat_small (k : ℕ) (l : ℕ → ℕ) (hk : 2 ≤ k) (h0 : 1 ≤ l 0) (h1 : 1 ≤ l (k - 1))
    (hsmall : (k = 2 ∧ Fintype.card (CatVert k l) = 5) ∨
      (k ≤ 4 ∧ Fintype.card (CatVert k l) = k + 2))
    (n : ℕ) (hn : 7 ≤ n) (G : SimpleGraph (Fin n)) : FMS1.runningTime (Cat k l) G ≤ 3 := by
  rcases hsmall with ⟨rfl, hc⟩ | ⟨hk4, hc⟩
  · have hs := hc
    rw [card_catVert, Fin.sum_univ_two] at hs
    simp only [Fin.val_zero, Fin.val_one] at hs
    have h1 : 1 ≤ l 1 := h1
    obtain ⟨e⟩ : Nonempty (Cat 2 l ≃g S12) := by
      rcases Nat.lt_or_ge (l 0) 2 with h | h
      · refine cat_iso_s12 l 0 (fun i hi => ?_) (by omega) hc
        interval_cases i <;> simp <;> omega
      · refine cat_iso_s12 l 1 (fun i hi => ?_) (by omega) hc
        interval_cases i <;> simp <;> omega
    rw [runningTime_congr_iso e]
    exact (Finset.le_sup' (fun G => FMS1.runningTime S12 G) (Finset.mem_univ G)).trans
      (lem_s12 n hn).1
  · obtain ⟨e⟩ : Nonempty (Cat k l ≃g pathGraph (k + 2)) := by
      refine cat_iso_path k l hk (fun i hi => ?_) hc
      rw [card_catVert] at hc
      interval_cases k <;> simp [Fin.sum_univ_succ] at hc h1 <;> interval_cases i <;> simp <;> omega
    rw [runningTime_congr_iso e]
    exact lem_path (k + 2) (by omega) G

end EveryCaterpillar
