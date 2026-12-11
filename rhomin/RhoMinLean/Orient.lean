/-
# PC paths as directed paths (positions on ℕ, permutation given by its values `f`)

`Arc f u v`: the edge {u, v} of H_f oriented so that P-edges leave even positions and V-edges leave odd
positions. If `f` preserves parity, every edge of H_f joins positions of different parity, so along a PC path
the colour of each step is (first colour) ⊕ (parity of the start) ⊕ (parity of the current vertex): a PC path
is a directed path of `Arc f` or the reverse of one (`alt_to_arc`). Hence a bound on directed simple paths in
{0, …, n−1} bounds ρ (`rho_le_of_bound`).
-/
import RhoMinLean.Defs
import RhoMinLean.Piece

namespace RhoMin

def PN (u v : ℕ) : Prop := u + 1 = v ∨ v + 1 = u
def VN (f : ℕ → ℕ) (u v : ℕ) : Prop := f u + 1 = f v ∨ f v + 1 = f u
def Arc (f : ℕ → ℕ) (u v : ℕ) : Prop := (PN u v ∧ u % 2 = 0) ∨ (VN f u v ∧ u % 2 = 1)

theorem walk_reverse {A : ℕ → ℕ → Prop} : ∀ l : List ℕ, Walk A l → Walk (fun u v => A v u) l.reverse
  | [], _ => by simp [Walk]
  | [x], _ => by simp [Walk]
  | x :: y :: l, h => by
    have ih := walk_reverse (y :: l) h.2
    rw [List.reverse_cons, walk_append]
    refine ⟨ih, by simp [Walk], ?_⟩
    intro u hu v hv
    simp only [List.reverse_cons, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.mem_def, Option.some.injEq, List.head?_cons] at hu hv
    subst hu; subst hv; exact h.1

variable {n : ℕ}

theorem alt_to_arc (σ : Equiv.Perm (Fin n)) (f : ℕ → ℕ) (hf : ∀ i : Fin n, (σ i).val = f i.val)
    (hpar : ∀ u, f u % 2 = u % 2) :
    ∀ (l : List (Fin n)) (x : Fin n) (c : Bool), Alt σ c (x :: l) →
      (c = decide (x.val % 2 = 1) → Walk (Arc f) ((x :: l).map Fin.val)) ∧
      (c = !decide (x.val % 2 = 1) → Walk (fun u v => Arc f v u) ((x :: l).map Fin.val))
  | [], x, c, _ => by simp [Walk]
  | y :: l, x, c, h => by
    obtain ⟨hxy, hrest⟩ := h
    have hpy : (y.val % 2 = 1) ↔ ¬ (x.val % 2 = 1) := by
      cases c
      · simp only [Adj, PAdj] at hxy; omega
      · simp only [Adj, VAdj, hf] at hxy
        have := hpar x.val; have := hpar y.val; omega
    have ih := alt_to_arc σ f hf hpar l y (!c) hrest
    constructor
    · intro hc
      refine ⟨?_, ih.1 (by rw [hc]; rcases Nat.mod_two_eq_zero_or_one x.val with h0 | h0 <;> simp [hpy, h0])⟩
      cases c
      · simp only [Adj, PAdj] at hxy
        exact Or.inl ⟨hxy, by simp at hc; omega⟩
      · simp only [Adj, VAdj, hf] at hxy
        exact Or.inr ⟨hxy, by simp at hc; omega⟩
    · intro hc
      refine ⟨?_, ih.2 (by rw [hc]; rcases Nat.mod_two_eq_zero_or_one x.val with h0 | h0 <;> simp [hpy, h0])⟩
      cases c
      · simp only [Adj, PAdj] at hxy
        exact Or.inl ⟨by unfold PN; omega, by simp at hc; omega⟩
      · simp only [Adj, VAdj, hf] at hxy
        exact Or.inr ⟨by unfold VN; omega, by simp at hc; omega⟩

/-- A bound on directed simple paths inside {0, …, n − 1} bounds ρ. -/
theorem rho_le_of_bound (σ : Equiv.Perm (Fin n)) (f : ℕ → ℕ) (hf : ∀ i : Fin n, (σ i).val = f i.val)
    (hpar : ∀ u, f u % 2 = u % 2) {B : ℕ} (hB : BoundR (Arc f) (Finset.range n) B) : rho σ ≤ B := by
  obtain ⟨l, ⟨hnd, c, halt⟩, hlen⟩ := exists_rho σ
  rw [← hlen]
  rcases l with _ | ⟨x, l⟩
  · simp
  have hnd' : ((x :: l).map Fin.val).Nodup := hnd.map Fin.val_injective
  have hin : ∀ u ∈ (x :: l).map Fin.val, u ∈ Finset.range n := by
    intro u hu; simp only [List.mem_map] at hu; obtain ⟨y, _, rfl⟩ := hu; simp
  have h := alt_to_arc σ f hf hpar l x c halt
  by_cases hc : c = decide (x.val % 2 = 1)
  · have := hB _ hnd' (h.1 hc) hin
    simpa using this
  · have hc' : c = !decide (x.val % 2 = 1) := by cases c <;> simp_all
    have hw := walk_reverse _ (h.2 hc')
    have := hB _ (List.nodup_reverse.2 hnd') hw (fun u hu => hin u (List.mem_reverse.1 hu))
    simpa using this

end RhoMin
