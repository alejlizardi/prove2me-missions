import EveryCaterpillar.Defs.Cat
import EveryCaterpillar.Defs.PathBlocks
import EveryCaterpillar.Support.CatGraph
import EveryCaterpillar.Support.NatBlocks

namespace EveryCaterpillar

open SimpleGraph

/-- The part of a caterpillar inside its explicit cover is a linear forest: the graph induced by `Cat k l`
on `catCover k l` is a disjoint union of paths. -/
theorem lem_cat_blocks (k : ℕ) (l : ℕ → ℕ) :
    ∃ P, IsPathBlocks ((Cat k l).induce (catCover k l : Set (CatVert k l))) P := by
  have hs : ∀ s : (catCover k l : Set (CatVert k l)), ∃ i : Fin k, s.1 = .inl i := by
    rintro ⟨i | x, hx⟩
    · exact ⟨i, rfl⟩
    · exact absurd hx (inr_notMem_catCover x)
  choose f hf using hs
  refine exists_pathBlocks_of_numbering _ (fun s => (f s).val) ?_ k (fun s => (f s).isLt) ?_
  · intro s t h
    refine Subtype.ext ?_
    rw [hf s, hf t, Fin.ext h]
  · intro s t
    rw [comap_adj]
    change (Cat k l).Adj s.1 t.1 ↔ _
    rw [hf s, hf t, cat_adj_spine]

end EveryCaterpillar
