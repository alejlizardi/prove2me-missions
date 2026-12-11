/-
# From "few representatives" to "no Tutte violator"

`odd_le_of_reps`: if every vertex of G − U is joined inside G − U to one of the vertices of `R`, then
G − U has at most |R| odd components (it has at most |R| components).
`not_violator`: if |V| is even and G − U has at most |U| + 1 odd components, then U is not a Tutte
violator (parity: the number of odd components of G − U ≡ |V| − |U|).
-/
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Set.Card

namespace RhoMin

open SimpleGraph

variable {V : Type*} [Fintype V]

/-- Reachability inside G − U, as a reflexive-transitive closure of surviving edges. -/
def RelOut (G : SimpleGraph V) (U : Finset V) (a b : V) : Prop := G.Adj a b ∧ a ∉ U ∧ b ∉ U

theorem odd_le_of_reps (G : SimpleGraph V) (U R : Finset V)
    (h : ∀ x ∉ U, ∃ r ∈ R, r ∉ U ∧ Relation.ReflTransGen (RelOut G U) r x) :
    ((⊤ : G.Subgraph).deleteVerts ↑U).coe.oddComponents.ncard ≤ R.card := by
  set H := ((⊤ : G.Subgraph).deleteVerts ↑U).coe with hH
  have hv : ∀ a, a ∉ U → a ∈ ((⊤ : G.Subgraph).deleteVerts ↑U).verts := by
    intro a ha; simp [ha]
  have hreach : ∀ a (ha : a ∉ U) b, Relation.ReflTransGen (RelOut G U) a b →
      ∀ hb : b ∉ U, H.Reachable ⟨a, hv a ha⟩ ⟨b, hv b hb⟩ := by
    intro a ha b hab
    induction hab with
    | refl => intro _; exact Reachable.refl _
    | tail _ hcd ih =>
      intro hd
      obtain ⟨hadj, hc, _⟩ := hcd
      refine (ih hc).trans (Adj.reachable ?_)
      show ((⊤ : G.Subgraph).deleteVerts ↑U).Adj _ _
      exact Subgraph.deleteVerts_adj.2 ⟨trivial, hc, trivial, hd, hadj⟩
  have key : ∀ C : H.ConnectedComponent, ∃ r, r ∈ R ∧ ∃ hr : r ∉ U,
      C = H.connectedComponentMk ⟨r, hv r hr⟩ := by
    intro C
    induction C using ConnectedComponent.ind with
    | h x =>
      obtain ⟨x, hx⟩ := x
      have hxU : x ∉ U := by simpa [Subgraph.deleteVerts_verts] using hx
      obtain ⟨r, hrR, hrU, hrx⟩ := h x hxU
      exact ⟨r, hrR, hrU, (ConnectedComponent.eq.2 (hreach r hrU x hrx hxU)).symm⟩
  choose f hfR hfU hf using key
  calc H.oddComponents.ncard ≤ (↑R : Set V).ncard := by
        refine Set.ncard_le_ncard_of_injOn f (fun C _ => hfR C) ?_
        intro C _ C' _ hCC
        rw [hf C, hf C']
        congr 1
        exact Subtype.ext hCC
    _ = R.card := Set.ncard_coe_finset R

theorem not_violator (G : SimpleGraph V) (U : Finset V) (heven : Even (Fintype.card V))
    (h : ((⊤ : G.Subgraph).deleteVerts ↑U).coe.oddComponents.ncard ≤ U.card + 1) :
    ¬ G.IsTutteViolator ↑U := by
  intro hv
  unfold IsTutteViolator at hv
  rw [Set.ncard_coe_finset] at hv
  have heq : ((⊤ : G.Subgraph).deleteVerts ↑U).coe.oddComponents.ncard = U.card + 1 := by omega
  have hpar := ((⊤ : G.Subgraph).deleteVerts ↑U).coe.odd_ncard_oddComponents
  rw [heq] at hpar
  have hcard : Nat.card ↥((⊤ : G.Subgraph).deleteVerts ↑U).verts = Fintype.card V - U.card := by
    rw [Nat.card_coe_set_eq, Subgraph.deleteVerts_verts, Subgraph.verts_top,
      ← Set.compl_eq_univ_sdiff]
    have := Set.ncard_add_ncard_compl (↑U : Set V)
    rw [Set.ncard_coe_finset, Nat.card_eq_fintype_card] at this
    omega
  rw [hcard] at hpar
  have hle : U.card ≤ Fintype.card V := Finset.card_le_univ U
  rcases heven with ⟨m, hm⟩
  rcases Nat.even_or_odd U.card with ⟨k, hk⟩ | ⟨k, hk⟩
  · have : Odd (U.card + 1) := ⟨k, by omega⟩
    obtain ⟨j, hj⟩ := hpar.1 this
    omega
  · have : ¬ Odd (U.card + 1) := by
      rw [Nat.not_odd_iff_even]; exact ⟨k + 1, by omega⟩
    apply this; apply hpar.2
    exact ⟨m - k - 1, by omega⟩

end RhoMin
