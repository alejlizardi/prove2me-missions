import EveryCaterpillar.Support.Process

/-!
# Monotonicity of the `T`-process in the start graph, for an arbitrary graph `T`
-/

namespace EveryCaterpillar

open SimpleGraph

variable {V W : Type*} [Fintype V]

/-- One round is monotone: if `G` is a subgraph of `G'` on the same vertex set, then `G_1` is a
subgraph of `G'_1`, because a copy of `T` in `G + e` is a copy of `T` in `G' + e`. -/
theorem hStep_mono_start (T : SimpleGraph W) {G G' : SimpleGraph V} (h : G ≤ G') :
    FMS1.hStep T G ≤ FMS1.hStep T G' := by
  intro x y hxy
  by_cases h' : G'.Adj x y
  · exact le_hStep T G' h'
  · obtain ⟨f, hf, hadj, he⟩ := (hStep_adj_iff T G hxy.ne fun hG => h' (h hG)).1 hxy
    exact (hStep_adj_iff T G' hxy.ne h').2
      ⟨f, hf, fun a b hab => (hadj a b hab).imp_left fun hG => h hG, he⟩

/-- Monotonicity of the process: if `G` is a subgraph of `G'` on the same vertex set, then `G_i`
is a subgraph of `G'_i` for every `i`. -/
theorem hProcess_mono_start (T : SimpleGraph W) {G G' : SimpleGraph V} (h : G ≤ G') (i : ℕ) :
    FMS1.hProcess T G i ≤ FMS1.hProcess T G' i := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [hProcess_succ, hProcess_succ]
    exact hStep_mono_start T ih

end EveryCaterpillar
