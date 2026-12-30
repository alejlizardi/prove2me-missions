import RainbowExample.Defs.TowerWalk
import RainbowExample.Defs.C0
import RainbowExample.Proofs.LemCount
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Tactic

namespace RainbowExample

open PerryRainbow

/-- A graph pulled back along an injective map keeps a proper colouring without rainbow cycle. -/
theorem rainbowFree_comap {V W : Type*} (G : SimpleGraph V) (g : W → V)
    (hg : Function.Injective g) (h : RainbowFree G) : RainbowFree (G.comap g) := by
  obtain ⟨c, h1, h2⟩ := h
  refine ⟨fun e => c (e.map g), ?_, ?_⟩
  · intro u v w huv huw hc
    exact hg (h1 huv huw hc)
  · intro v p hp hr
    let φ : G.comap g →g G := ⟨g, fun h => h⟩
    refine h2 (p.map φ) (hp.map (f := φ) hg) ?_
    unfold IsRainbow at hr ⊢
    rw [SimpleGraph.Walk.edges_map, List.map_map]
    exact hr

/-- A graph on `n` vertices of any type, with a proper colouring without rainbow cycle, has at most
`f n` edges. -/
theorem ncard_le_f {V : Type*} [Finite V] (G : SimpleGraph V) (h : RainbowFree G) (n : ℕ)
    (hn : Nat.card V = n) : G.edgeSet.ncard ≤ f n := by
  let e : Fin n ≃ V := (Finite.equivFinOfCardEq hn).symm
  have hb : BddAbove {m : ℕ | ∃ H : SimpleGraph (Fin n), RainbowFree H ∧ H.edgeSet.ncard = m} := by
    refine ⟨Nat.card (Sym2 (Fin n)), ?_⟩
    rintro m ⟨H, -, rfl⟩
    exact Set.ncard_le_card _
  refine le_csSup hb ⟨G.comap e, rainbowFree_comap G e e.injective h, ?_⟩
  exact Nat.card_congr (SimpleGraph.Iso.comap e G).mapEdgeSet

/-- A colour joins a vertex to at most one other vertex. -/
theorem towerJoins_unique {j : ℕ} (c : TowerColour j) (u v w : TowerVertex j)
    (h : towerJoins c u v) (h' : towerJoins c u w) : v = w := by
  rcases u with x | x <;> rcases v with y | y <;> rcases w with z | z <;>
    simp only [towerJoins] at h h'
  · rw [← h, ← h']
  · congr 1
    funext l
    have h1 := congrFun (h.trans h'.symm) l
    simp only [towerStep] at h1
    split_ifs at h1
    · exact neg_injective h1
    · exact add_right_cancel h1
    · exact h1

/-- If no nonempty closed walk of `G_j` has pairwise different colours, then the colouring
of `G_j` by its own colours is proper and has no rainbow cycle. -/
theorem tower_colouring (j : ℕ) (hj : 1 ≤ j)
    (hno : ∀ (v : TowerVertex j) (p : (tower j).Walk v v) (cs : List (TowerColour j)),
      IsWalkColours p cs → 1 ≤ p.length → ¬ cs.Nodup) :
    ∃ C : Sym2 (TowerVertex j) → TowerColour j,
      (∀ u v, (tower j).Adj u v → towerJoins (C s(u, v)) u v) ∧
      IsProper (tower j) C ∧ NoRainbowCycle (tower j) C := by
  have hex : ∀ e : Sym2 (TowerVertex j), ∃ c : TowerColour j,
      ∀ u v, e = s(u, v) → (tower j).Adj u v → towerJoins c u v := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      by_cases hab : (tower j).Adj a b
      · have h0 : ∃ c : TowerColour j, towerJoins c a b ∧ towerJoins c b a := by
          rcases a with x | x <;> rcases b with y | y
          · exact hab.elim
          · obtain ⟨c, hc⟩ := hab
            exact ⟨c, hc, hc⟩
          · obtain ⟨c, hc⟩ := hab
            exact ⟨c, hc, hc⟩
          · exact hab.elim
        obtain ⟨c, h1, h2⟩ := h0
        refine ⟨c, fun u v he _ => ?_⟩
        rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h1
        · exact h2
      · refine ⟨⟨(⟨0, hj⟩, 0), Or.inl rfl⟩, fun u v he huv => (hab ?_).elim⟩
        rw [← SimpleGraph.mem_edgeSet, he]
        exact huv
  choose k hk using hex
  refine ⟨k, fun u v huv => hk _ u v rfl huv, ?_, ?_⟩
  · intro u v w huv huw hc
    have h1 := hk _ u v rfl huv
    rw [hc] at h1
    exact towerJoins_unique _ u v w h1 (hk _ u w rfl huw)
  · intro v p hp hr
    refine hno v p (p.edges.map k) ?_ (by have := hp.three_le_length; omega) hr
    unfold IsWalkColours SimpleGraph.Walk.edges
    rw [List.map_map, List.forall₂_map_right_iff, List.forall₂_same]
    intro d _
    exact hk _ d.fst d.snd rfl d.adj

/-- The same colouring with natural numbers as colours. -/
theorem tower_rainbowFree (j : ℕ) (hj : 1 ≤ j)
    (hno : ∀ (v : TowerVertex j) (p : (tower j).Walk v v) (cs : List (TowerColour j)),
      IsWalkColours p cs → 1 ≤ p.length → ¬ cs.Nodup) : RainbowFree (tower j) := by
  obtain ⟨C, -, h1, h2⟩ := tower_colouring j hj hno
  refine ⟨fun e => (Fintype.equivFin (TowerColour j) (C e) : ℕ), ?_, ?_⟩
  · intro u v w huv huw hc
    exact h1 huv huw ((Fintype.equivFin _).injective (Fin.ext hc))
  · intro v p hp hr
    refine h2 p hp ?_
    unfold IsRainbow at hr ⊢
    refine List.Nodup.of_map (fun c => (Fintype.equivFin (TowerColour j) c : ℕ)) ?_
    rw [List.map_map]
    exact hr

/-- `f(2 * 3^j) ≥ (2j+1) 3^j`, from the claim that `G_j` has no closed walk with pairwise different
colours. -/
theorem tower_le_f (j : ℕ) (hj : 1 ≤ j)
    (hno : ∀ (v : TowerVertex j) (p : (tower j).Walk v v) (cs : List (TowerColour j)),
      IsWalkColours p cs → 1 ≤ p.length → ¬ cs.Nodup) : (2 * j + 1) * 3 ^ j ≤ f (2 * 3 ^ j) := by
  rw [← count_edges j hj]
  exact ncard_le_f _ (tower_rainbowFree j hj hno) _ (lem_count.1 j hj).1

end RainbowExample
