import FMS1.Cycbp.Basic
import FMS1.Cycbp.Upper

/-!
# Support `sup.k3_upper`: the `K_3`-process on `n` vertices stops within `⌈log₂(n − 1)⌉` rounds

In the triangle process, for `x, y` joined by a shortest path `v₀ … v_d`, each `v_j v_{j+2}` is
present after one round, so distances in a component satisfy `d_{i+1} ≤ ⌈d_i / 2⌉`; vertices in
different components are never joined. Every distance is at most `n − 1`, so after
`Nat.clog 2 (n − 1)` rounds every component is a clique and the process is stable
(main.tex l.148).
-/

namespace Cycbp

open SimpleGraph

/-- Split a walk into two pieces of prescribed lengths. -/
theorem k3_walk_split {V : Type*} {G : SimpleGraph V} :
    ∀ {x y : V} (p : G.Walk x y) (a b : ℕ), p.length = a + b →
      ∃ u, ∃ q : G.Walk x u, ∃ r : G.Walk u y, q.length = a ∧ r.length = b := by
  intro x y p
  induction p with
  | nil => intro a b h; exact ⟨_, Walk.nil, Walk.nil, by simp at h ⊢; omega, by simp at h ⊢; omega⟩
  | @cons x z y hxz q ih =>
    intro a b h
    rcases a with _ | a
    · exact ⟨x, Walk.nil, Walk.cons hxz q, rfl, by simpa using h⟩
    · obtain ⟨u, q1, r1, h1, h2⟩ := ih a b (by simp at h; omega)
      exact ⟨u, Walk.cons hxz q1, r1, by simp [h1], h2⟩

/-- A walk of length at most `2^i` in `G` joins vertices adjacent or equal in `proc 3 G i`. -/
theorem k3_adj_of_walk {V : Type*} (G : SimpleGraph V) (i : ℕ) :
    ∀ {x y : V} (p : G.Walk x y), p.length ≤ 2 ^ i → x = y ∨ (proc 3 G i).Adj x y := by
  induction i with
  | zero =>
    intro x y p hp
    cases p with
    | nil => exact Or.inl rfl
    | cons h q =>
      cases q with
      | nil => exact Or.inr h
      | cons h' q' => simp at hp
  | succ i ih =>
    intro x y p hp
    have key : ∀ {x u y : V}, (x = u ∨ (proc 3 G i).Adj x u) → (u = y ∨ (proc 3 G i).Adj u y) →
        x = y ∨ (proc 3 G (i + 1)).Adj x y := by
      intro x u y h1 h2
      have hm := proc_mono 3 G (Nat.le_succ i)
      rcases h1 with rfl | h1
      · rcases h2 with rfl | h2
        · exact Or.inl rfl
        · exact Or.inr (hm h2)
      rcases h2 with rfl | h2
      · exact Or.inr (hm h1)
      by_cases hxy : x = y
      · exact Or.inl hxy
      right
      rw [proc_succ]
      refine Or.inr ⟨hxy, Walk.cons h1 (Walk.cons h2 Walk.nil), ?_, by simp⟩
      have hxu : x ≠ u := (proc 3 G i).ne_of_adj h1
      have huy : u ≠ y := (proc 3 G i).ne_of_adj h2
      simp [Walk.cons_isPath_iff, hxu, huy, hxy]
    by_cases hle : p.length ≤ 2 ^ i
    · exact key (ih p hle) (Or.inl rfl)
    · obtain ⟨u, q, r, hq, hr⟩ := k3_walk_split p (2 ^ i) (p.length - 2 ^ i) (by omega)
      have : r.length ≤ 2 ^ i := by rw [pow_succ] at hp; omega
      exact key (ih q (by omega)) (ih r this)

/-- For every graph `G` on `Fin n`, `τ_{K_3}(G) ≤ ⌈log₂(n − 1)⌉` (as `Nat.clog 2 (n - 1)`). -/
theorem runTime_three_le (n : ℕ) (G : SimpleGraph (Fin n)) :
    runTime 3 G ≤ Nat.clog 2 (n - 1) := by
  set t := Nat.clog 2 (n - 1) with ht
  apply runTime_le
  have hclique : ∀ x y : Fin n, G.Reachable x y → x ≠ y → (proc 3 G t).Adj x y := by
    intro x y hr hne
    obtain ⟨p⟩ := hr
    classical
    have hlt := (p.bypass_isPath).length_lt
    simp only [Fintype.card_fin] at hlt
    have h2 : n - 1 ≤ 2 ^ t := Nat.le_pow_clog (b := 2) (by norm_num) (n - 1)
    rcases k3_adj_of_walk G t p.bypass (by omega) with h | h
    · exact absurd h hne
    · exact h
  apply le_antisymm (proc_mono 3 G (Nat.le_succ t))
  rw [proc_succ]
  intro x y h
  rcases h with h | ⟨hne, p, _, hl⟩
  · exact h
  · apply hclique x y _ hne
    exact reach_of_walk (reach_proc (k := 3) G t) p

end Cycbp
