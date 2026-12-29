import FMS1.Defs.RunningTime
import EveryCaterpillar.Defs.PathBlocks
import EveryCaterpillar.Support.ForestMap

namespace EveryCaterpillar

open SimpleGraph

/-- How a new pair is found for a linear forest. Let `F` be the disjoint union of the paths listed in
`P`. Suppose vertices of the host are arranged, without repetition, in lists `Q` with the same lengths
as those of `P` (in any order), such that any two consecutive entries of a list are adjacent in `H` or
are the pair `xy`, and `x`, `y` are consecutive in one of the lists. Then `x` and `y` are adjacent
after one round of the `F`-process from `H`. The host may have more vertices than `F`. -/
theorem lem_forest_step {V S : Type*} [Fintype V] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (H : SimpleGraph V) (x y : V) (Q : List (List V))
    (hlen : (Q.map List.length).Perm (P.map List.length)) (hnodup : Q.flatten.Nodup)
    (hchain : ∀ l ∈ Q, l.IsChain fun u v => H.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x))
    (hxy : ∃ l ∈ Q, Consec l x y) : (FMS1.hStep F H).Adj x y := by
  obtain ⟨Q', hQ, hQ'⟩ := exists_perm_of_map_perm List.length hlen Q rfl
  obtain ⟨f, rfl⟩ := exists_map_map_eq x P Q' hP.nodup hQ'
  have hn : (P.flatten.map f).Nodup := by
    rw [List.map_flatten]
    exact hQ.flatten.nodup_iff.1 hnodup
  have hpair : ∀ l ∈ P, ∀ a b, [a, b] <:+: l →
      H.Adj (f a) (f b) ∨ (f a = x ∧ f b = y) ∨ (f a = y ∧ f b = x) := by
    intro l hl a b hab
    have h1 := (hchain (l.map f) (hQ.mem_iff.2 (List.mem_map_of_mem hl))).infix (hab.map f)
    simpa using h1
  have hback : ∀ (l : List S) (u v : V), [u, v] <:+: l.map f →
      ∃ a b, [a, b] <:+: l ∧ f a = u ∧ f b = v := by
    rintro l u v ⟨s, t, h⟩
    obtain ⟨l1, l2, rfl, h1, -⟩ := List.map_eq_append_iff.1 h.symm
    obtain ⟨l3, l4, rfl, -, h2⟩ := List.map_eq_append_iff.1 h1
    obtain ⟨a, l5, rfl, ha, h3⟩ := List.map_eq_cons_iff.1 h2
    obtain ⟨b, l6, rfl, hb, h4⟩ := List.map_eq_cons_iff.1 h3
    obtain rfl := List.map_eq_nil_iff.1 h4
    exact ⟨a, b, ⟨l3, l2, rfl⟩, ha, hb⟩
  refine hStep_adj_of_copy F H f
    (fun a b hab => List.inj_on_of_nodup_map hn (hP.mem a) (hP.mem b) hab) ?_ ?_
  · intro a b hab
    obtain ⟨l, hl, h | h⟩ := (hP.adj_iff a b).1 hab
    · exact hpair l hl a b h
    · rcases hpair l hl b a h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · obtain ⟨l, hl, h⟩ := hxy
    obtain ⟨l, hlP, rfl⟩ := List.mem_map.1 (hQ.mem_iff.1 hl)
    rcases h with h | h
    · obtain ⟨a, b, hab, ha, hb⟩ := hback l x y h
      exact ⟨a, b, (hP.adj_iff a b).2 ⟨l, hlP, Or.inl hab⟩, ha, hb⟩
    · obtain ⟨b, a, hab, hb, ha⟩ := hback l y x h
      exact ⟨a, b, (hP.adj_iff a b).2 ⟨l, hlP, Or.inr hab⟩, ha, hb⟩

end EveryCaterpillar
