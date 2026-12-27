import KMeansLine.Defs.Changes
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Order.Monotone.Defs
import Mathlib.Tactic

namespace KMeansLine

theorem lem_W_self (a : ℕ) (s : ℕ → Bool) : changes a a s = 0 := by
  simp [changes]

theorem lem_W_step (a : ℕ) (s : ℕ → Bool) :
    changes a (a + 1) s = if s a ≠ s (a + 1) then 1 else 0 := by
  unfold changes
  rw [Nat.Ico_succ_singleton, Finset.filter_singleton]
  split_ifs <;> simp

theorem lem_W_add (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (s : ℕ → Bool) :
    changes a c s = changes a b s + changes b c s := by
  unfold changes
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union,
    Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c)

theorem lem_W_congr (a b : ℕ) (s t : ℕ → Bool) (h : ∀ j, a ≤ j → j ≤ b → s j = t j) :
    changes a b s = changes a b t := by
  unfold changes
  congr 1
  apply Finset.filter_congr
  intro j hj
  rw [Finset.mem_Ico] at hj
  rw [h j hj.1 hj.2.le, h (j + 1) (by omega) (by omega)]

theorem lem_W_pos (a b : ℕ) (hab : a ≤ b) (s : ℕ → Bool) (h : s a ≠ s b) :
    1 ≤ changes a b s := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd rfl h
  | succ n hn ih =>
    rw [lem_W_add a n (n + 1) hn (Nat.le_succ n), lem_W_step]
    by_cases h' : s a = s n
    · rw [if_pos (h' ▸ h)]
      omega
    · have := ih h'
      omega

theorem lem_W_first (A B : ℕ) (hAB : A ≤ B) (s : ℕ → Bool) (phi : ℕ → ℕ)
    (hmaps : Set.MapsTo phi (Set.Icc A B) (Set.Icc A B))
    (hmono : MonotoneOn phi (Set.Icc A B)) :
    changes A B (s ∘ phi) ≤ changes A B s := by
  have key : ∀ n, A ≤ n → n ≤ B →
      changes A n (s ∘ phi) ≤ changes (phi A) (phi n) s := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro _; simp [lem_W_self]
    | succ n hn ih =>
      intro hB
      have h1 : phi A ≤ phi n := hmono ⟨le_rfl, hAB⟩ ⟨hn, by omega⟩ hn
      have h2 : phi n ≤ phi (n + 1) :=
        hmono ⟨hn, by omega⟩ ⟨by omega, hB⟩ (Nat.le_succ n)
      have h3 := ih (by omega)
      rw [lem_W_add A n (n + 1) hn (Nat.le_succ n), lem_W_step, lem_W_add _ _ _ h1 h2]
      split_ifs with h
      · have := lem_W_pos _ _ h2 s h
        omega
      · omega
  have hA := hmaps (show A ∈ Set.Icc A B from ⟨le_rfl, hAB⟩)
  have hB := hmaps (show B ∈ Set.Icc A B from ⟨hAB, le_rfl⟩)
  have hm : phi A ≤ phi B := hmono ⟨le_rfl, hAB⟩ ⟨hAB, le_rfl⟩ hAB
  have h1 := key B hAB le_rfl
  rw [lem_W_add A (phi A) B hA.1 hA.2 s, lem_W_add (phi A) (phi B) B hm hB.2 s]
  omega

/-- **W (words).** Let `A ≤ B`, let `s` be a Boolean word on `[A, B]` and let `phi` map `[A, B]`
into itself and be non-decreasing there. Then `changes (s ∘ phi) ≤ changes s`. If also
`A < i < B`, `i` is not in the image of `[A, B]` under `phi`, and `s (i-1) = s (i+1) ≠ s i`, then
`changes (s ∘ phi) ≤ changes s - 2`, stated additively to avoid truncated subtraction. -/
theorem lem_W (A B : ℕ) (hAB : A ≤ B) (s : ℕ → Bool) (phi : ℕ → ℕ)
    (hmaps : Set.MapsTo phi (Set.Icc A B) (Set.Icc A B))
    (hmono : MonotoneOn phi (Set.Icc A B)) :
    changes A B (s ∘ phi) ≤ changes A B s ∧
    ∀ i : ℕ, A < i → i < B → i ∉ phi '' Set.Icc A B →
      s (i - 1) = s (i + 1) → s (i + 1) ≠ s i →
      changes A B (s ∘ phi) + 2 ≤ changes A B s := by
  refine ⟨lem_W_first A B hAB s phi hmaps hmono, ?_⟩
  intro i hAi hiB himg heq hne
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel] at heq
  let t : ℕ → Bool := fun j => if j = m + 1 then s m else s j
  have ht : ∀ j, j ≠ m + 1 → s j = t j := fun j hj => (if_neg hj).symm
  have ht' : t (m + 1) = s m := if_pos rfl
  have hcomp : changes A B (s ∘ phi) = changes A B (t ∘ phi) :=
    lem_W_congr _ _ _ _ fun j h1 h2 => ht _ fun h => himg ⟨j, ⟨h1, h2⟩, h⟩
  have hfirst := lem_W_first A B hAB t phi hmaps hmono
  have split : ∀ u : ℕ → Bool, changes A B u = changes A m u +
      (changes m (m + 1) u + changes (m + 1) (m + 1 + 1) u) + changes (m + 1 + 1) B u := by
    intro u
    rw [lem_W_add A m B (by omega) (by omega), lem_W_add m (m + 1) B (by omega) (by omega),
      lem_W_add (m + 1) (m + 1 + 1) B (by omega) (by omega)]
    omega
  have e1 : changes A m s = changes A m t :=
    lem_W_congr _ _ _ _ fun j _ _ => ht _ (by omega)
  have e2 : changes (m + 1 + 1) B s = changes (m + 1 + 1) B t :=
    lem_W_congr _ _ _ _ fun j _ _ => ht _ (by omega)
  have t1 : changes m (m + 1) t = 0 := by
    rw [lem_W_step, if_neg]
    rw [ht', ← ht m (by omega)]
    simp
  have t2 : changes (m + 1) (m + 1 + 1) t = 0 := by
    rw [lem_W_step, if_neg]
    rw [ht', ← ht (m + 1 + 1) (by omega), heq]
    simp
  have s1 : changes m (m + 1) s = 1 := by
    rw [lem_W_step, if_pos (heq ▸ hne)]
  have s2 : changes (m + 1) (m + 1 + 1) s = 1 := by
    rw [lem_W_step, if_pos hne.symm]
  have hs := split s
  have ht3 := split t
  omega

end KMeansLine

