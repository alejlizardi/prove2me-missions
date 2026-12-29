import Mathlib.Combinatorics.SimpleGraph.Basic
import FMS1.Defs.MaxRunningTime
import EveryCaterpillar.Support.Process

namespace EveryCaterpillar

open SimpleGraph

/-- If `x` has at least `d - 1` neighbours in `G`, then after one round of the `K_{1,d}`-process
`x` is adjacent to every other vertex. -/
theorem star_hStep_adj {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ} (hd : 1 ≤ d) {x y : V}
    (hne : x ≠ y) (S : Finset V) (hS : ∀ v ∈ S, G.Adj x v) (hcard : d ≤ S.card + 1) :
    (FMS1.hStep (completeBipartiteGraph (Fin 1) (Fin d)) G).Adj x y := by
  classical
  by_cases hxy : G.Adj x y
  · exact le_hStep _ _ hxy
  obtain ⟨S', hS', hc⟩ := Finset.exists_subset_card_eq (show d - 1 ≤ S.card by omega)
  have hy : y ∉ S' := fun h => hxy (hS y (hS' h))
  have hx : x ∉ insert y S' := fun h => by
    rcases Finset.mem_insert.1 h with h | h
    · exact hne h
    · exact G.loopless.irrefl x (hS x (hS' h))
  have hc' : (insert y S').card = d := by rw [Finset.card_insert_of_notMem hy]; omega
  let e := (Finset.equivFinOfCardEq hc').symm
  have hadj : ∀ i, G.Adj x (e i) ∨ (e i : V) = y := fun i => by
    rcases Finset.mem_insert.1 (e i).2 with h | h
    · exact Or.inr h
    · exact Or.inl (hS _ (hS' h))
  rw [hStep_adj_iff _ _ hne hxy]
  refine ⟨Sum.elim (fun _ => x) (fun i => (e i : V)), ?_, ?_,
    Sum.inl 0, Sum.inr (e.symm ⟨y, Finset.mem_insert_self _ _⟩), by simp, rfl, by simp⟩
  · refine Function.Injective.sumElim (fun a b _ => Subsingleton.elim a b)
      (fun a b h => e.injective (Subtype.ext h)) (fun a b h => hx ?_)
    rw [h]
    exact (e b).2
  · rintro (a | a) (b | b) hab
    · simp at hab
    · rcases hadj b with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨rfl, h⟩)
    · rcases hadj a with h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨h, rfl⟩)
    · simp at hab

/-- If a round of the `K_{1,d}`-process adds a pair, then `d ≥ 1` and one end `z` of the pair
(the centre of the new star) has at least `d - 1` neighbours before the round. -/
theorem star_center {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ} {x y : V}
    (hxy : ¬ G.Adj x y)
    (h : (FMS1.hStep (completeBipartiteGraph (Fin 1) (Fin d)) G).Adj x y) :
    1 ≤ d ∧ ∃ z w, z ≠ w ∧ ¬ G.Adj z w ∧
      ∃ S : Finset V, (∀ v ∈ S, G.Adj z v) ∧ d ≤ S.card + 1 := by
  classical
  have hne : x ≠ y := h.ne
  obtain ⟨f, hf, hadj, a, b, hab, ha, hb⟩ := (hStep_adj_iff _ _ hne hxy).1 h
  have key : ∀ (j : Fin d) (z w : V), z ≠ w → ¬ G.Adj z w → f (Sum.inl 0) = z →
      f (Sum.inr j) = w → (z = x ∧ w = y ∨ z = y ∧ w = x) →
      1 ≤ d ∧ ∃ z w, z ≠ w ∧ ¬ G.Adj z w ∧
        ∃ S : Finset V, (∀ v ∈ S, G.Adj z v) ∧ d ≤ S.card + 1 := by
    intro j z w hzw hn hz hw hor
    have hj := j.2
    refine ⟨by omega, z, w, hzw, hn,
      (Finset.univ.erase j).image (fun i => f (Sum.inr i)), ?_, ?_⟩
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      have hij : i ≠ j := (Finset.mem_erase.1 hi).1
      have hiw : f (Sum.inr i) ≠ w := fun h => hij (Sum.inr_injective (hf (h.trans hw.symm)))
      have h1 := hadj (Sum.inl 0) (Sum.inr i) (by simp)
      rw [hz] at h1
      rcases h1 with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1
      · rcases hor with ⟨_, h4⟩ | ⟨h3, _⟩
        · exact absurd (h2.trans h4.symm) hiw
        · exact absurd (h1.symm.trans h3) hne
      · rcases hor with ⟨h3, _⟩ | ⟨_, h4⟩
        · exact absurd (h3.symm.trans h1) hne
        · exact absurd (h2.trans h4.symm) hiw
    · rw [Finset.card_image_of_injective _ (fun i i' h => Sum.inr_injective (hf h)),
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      omega
  rcases a with a | a <;> rcases b with b | b
  · simp at hab
  · rw [Subsingleton.elim a 0] at ha
    exact key b x y hne hxy ha hb (Or.inl ⟨rfl, rfl⟩)
  · rw [Subsingleton.elim b 0] at hb
    exact key a y x hne.symm (fun h => hxy h.symm) hb ha (Or.inr ⟨rfl, rfl⟩)
  · simp at hab

/-- Up to the running time of the `K_{1,d}`-process, `G_i` has at least `i` universal vertices. -/
theorem star_universal {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    ∀ i, i ≤ FMS1.runningTime (completeBipartiteGraph (Fin 1) (Fin d)) G →
      ∃ U : Finset V, i ≤ U.card ∧ ∀ u ∈ U, ∀ v, u ≠ v →
        (FMS1.hProcess (completeBipartiteGraph (Fin 1) (Fin d)) G i).Adj u v := by
  classical
  intro i
  induction i with
  | zero => exact fun _ => ⟨∅, le_rfl, by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨U, hU, hadj⟩ := ih (by omega)
    obtain ⟨x, y, hxy, h⟩ := exists_new_adj (show i < _ from hi)
    obtain ⟨hd, z, w, hzw, hn, S, hS, hc⟩ := star_center hxy h
    have hz : z ∉ U := fun h => hn (hadj z h w hzw)
    refine ⟨insert z U, by rw [Finset.card_insert_of_notMem hz]; omega, fun u hu v huv => ?_⟩
    rw [hProcess_succ]
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact star_hStep_adj hd huv S hS hc
    · exact le_hStep _ _ (hadj u hu v huv)

/-- Lemma 3.1 of Fabian, Morris and Szabó (arXiv:2311.18786v2, p. 7), upper bound for stars.
For `T = K_{1,t-1}`, the star on `t ≥ 1` vertices (one centre joined to `t - 1` leaves), and every
`n`, the maximum running time of the `T`-bootstrap process over all starting graphs on `n`
vertices satisfies `M_T(n) ≤ t - 1`. The hypothesis `1 ≤ t` says that `K_{1,t-1}` makes sense,
so the subtraction `t - 1` is the true one. -/
theorem lem_star (t : ℕ) (ht : 1 ≤ t) (n : ℕ) :
    FMS1.maxRunningTime (completeBipartiteGraph (Fin 1) (Fin (t - 1))) n ≤ t - 1 := by
  refine maxRunningTime_le fun G => ?_
  generalize t - 1 = d
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨x, y, hxy, h⟩ := exists_new_adj hlt
  have hd := (star_center hxy h).1
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  obtain ⟨U, hU, hadj⟩ := star_universal G (e + 1) e (by omega)
  refine absurd (runningTime_le_of_eq_top (j := e + 1) ?_) (not_le.2 hlt)
  rw [eq_top_iff]
  intro u v huv
  have huv : u ≠ v := huv
  rw [hProcess_succ]
  by_cases hu : u ∈ U
  · exact le_hStep _ _ (hadj u hu v huv)
  · exact star_hStep_adj hd huv U
      (fun w hw => (hadj w hw u (fun h => hu (h ▸ hw))).symm) (by omega)

end EveryCaterpillar
