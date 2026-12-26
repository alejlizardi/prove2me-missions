/-
# Lemma R for two lists with the same elements

`RhoMin.reach` (library `RhoMinLean`, imported as a theorem; NGT-D25 = Q-RM-BS.1) is stated for
`H_σ` on `Fin m`: P-edges join consecutive positions, V-edges join `σ⁻¹ w`, `σ⁻¹ (w + 1)`. Two
duplicate-free lists `P`, `V` with the same elements are this graph after relabelling: the vertex at
index `i` of `P` is `P[i]`, and its index in `V` is `σ i`. So from the head of `P` every other element
is the end of a path alternating between edges of `V` and of `P`, first step an edge of `V`.
-/
import RhoMinK.Support.ListPath
import RhoMinLean.Lower

namespace RhoMinK

variable {α : Type*}

theorem reachL [DecidableEq α] (P V : List α) (hP : P.Nodup) (hV : V.Perm P) (x t : α)
    (hx : P.head? = some x) (ht : t ∈ P) (htx : t ≠ x) :
    ∃ r : List α, r.Nodup ∧ (∀ v ∈ r, v ∈ P) ∧ r.head? = some x ∧ r.getLast? = some t ∧
      AltL P V true r := by
  have hlen : V.length = P.length := hV.length_eq
  have hmemV : ∀ i : Fin P.length, P[i] ∈ V := fun i => hV.mem_iff.2 (List.getElem_mem _)
  let sf : Fin P.length → Fin P.length := fun i =>
    ⟨V.idxOf P[i], lt_of_lt_of_eq (List.idxOf_lt_length_iff.2 (hmemV i)) hlen⟩
  have sf_inj : Function.Injective sf := by
    intro i j h
    simp only [sf, Fin.mk.injEq] at h
    rw [List.idxOf_inj (hmemV i)] at h
    exact Fin.ext ((hP.getElem_inj_iff).1 h)
  let σ : Equiv.Perm (Fin P.length) := Equiv.ofBijective sf (Finite.injective_iff_bijective.1 sf_inj)
  have hσ : ∀ i, σ i = sf i := fun i => rfl
  -- the edges of `H_σ` are edges of `P` and `V`
  have hP' : ∀ i j : Fin P.length, i.val + 1 = j.val → Succ P P[i] P[j] := by
    rintro i ⟨j, hj⟩ h
    simp only at h
    subst h
    exact succ_getElem P i hj
  have hV' : ∀ i j : Fin P.length, (σ i).val + 1 = (σ j).val → Succ V P[i] P[j] := by
    intro i j h
    simp only [hσ, sf] at h
    have hi : V.idxOf P[i] + 1 < V.length := by
      rw [h]; exact List.idxOf_lt_length_iff.2 (hmemV j)
    have key : ∀ (b : ℕ) (hb : b < V.length), b = V.idxOf P[j] → V[b] = P[j] := by
      intro b hb hb'; simp only [hb', List.getElem_idxOf]
    have := succ_getElem V (V.idxOf P[i]) hi
    rwa [List.getElem_idxOf, key _ _ h] at this
  have hmap : ∀ (l : List (Fin P.length)) (c : Bool), RhoMin.Alt σ c l →
      AltL P V c (l.map fun i => P[i]) := by
    intro l
    induction l with
    | nil => intro c _; trivial
    | cons a l ih =>
      intro c h
      rcases l with _ | ⟨b, l⟩
      · trivial
      · simp only [List.map_cons] at ih ⊢
        refine ⟨?_, ih (!c) h.2⟩
        have h1 := h.1
        cases c
        · simp only [RhoMin.Adj, RhoMin.PAdj] at h1
          simp only [Bool.false_eq_true, if_false]
          rcases h1 with h1 | h1
          · exact Or.inl (hP' a b h1)
          · exact Or.inr (hP' b a h1)
        · simp only [RhoMin.Adj, RhoMin.VAdj] at h1
          simp only [if_true]
          rcases h1 with h1 | h1
          · exact Or.inl (hV' a b h1)
          · exact Or.inr (hV' b a h1)
  have hm : 0 < P.length := by
    cases P with
    | nil => simp at hx
    | cons a P => simp
  have hx0 : P[0]'hm = x := by
    cases P with
    | nil => simp at hm
    | cons a P => simpa using hx
  have htl : P.idxOf t < P.length := List.idxOf_lt_length_iff.2 ht
  have hPt : P[P.idxOf t] = t := List.getElem_idxOf htl
  obtain ⟨l, hnd, halt, hlast⟩ := RhoMin.reach σ ⟨0, hm⟩ rfl ⟨P.idxOf t, htl⟩ (by
    intro h
    simp only [Fin.mk.injEq] at h
    apply htx
    rw [← hPt, ← hx0]
    simp only [h])
  refine ⟨(⟨0, hm⟩ :: l).map (fun i => P[i]), ?_, ?_, ?_, ?_, hmap _ true halt⟩
  · exact List.Nodup.map (fun i j h => Fin.ext ((hP.getElem_inj_iff).1 h)) hnd
  · intro v hv
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
    exact List.getElem_mem _
  · simp [hx0]
  · rw [List.getLast?_map, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hlast]
    simp [hPt]

end RhoMinK
