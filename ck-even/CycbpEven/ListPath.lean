/-
# Paths given as lists of vertices

Tools for the even case of the C_k-process (CT-EVEN, FINDINGS R3).

* `hasKPath_of_list`  : a duplicate-free list whose consecutive entries are adjacent is a k-path.
* `adj_succ_of_list`  : the hop principle: such a list with `k` entries in `G_r` joins its ends in `G_{r+1}`.
* `alt bs as`         : the list `b₁, a₁, b₂, a₂, …`.
* `isChain_alt`       : in a graph that contains every pair with different colours, an alternating
                        list is a chain.
* `exists_list_avoid` : a finite set with enough elements contains `n` distinct elements outside a
                        given list.

Status: 0 `sorry`, 0 `axiom`.
-/
import FMS1.Cycbp.ChordBase
import FMS1.Cycbp.PathFn
import Mathlib.Data.Finset.Card

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-! ### Lists as paths -/

theorem exists_walk_of_list (G : SimpleGraph V) :
    ∀ (l : List V) (x : V), List.IsChain G.Adj (x :: l) →
      ∃ (y : V) (p : G.Walk x y), p.support = x :: l ∧ (x :: l).getLast? = some y
  | [], x, _ => ⟨x, .nil, rfl, rfl⟩
  | a :: l, x, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨y, p, hp, hy⟩ := exists_walk_of_list G l a h.2
    refine ⟨y, .cons h.1 p, by simp [hp], ?_⟩
    rw [List.getLast?_cons_cons]
    exact hy

/-- A list `x :: l` without repetitions whose consecutive entries are adjacent in `G`, with last
entry `y` and `k` entries in all, is a path on `k` vertices from `x` to `y`. -/
theorem hasKPath_of_list {G : SimpleGraph V} {l : List V} {x y : V} {k : ℕ}
    (hc : List.IsChain G.Adj (x :: l)) (hn : (x :: l).Nodup)
    (hy : (x :: l).getLast? = some y) (hk : l.length + 1 = k) : HasKPath G k x y := by
  obtain ⟨y', p, hp, hy'⟩ := exists_walk_of_list G l x hc
  obtain rfl : y' = y := by
    rw [hy] at hy'
    exact (Option.some.inj hy').symm
  refine ⟨p, ?_, ?_⟩
  · rw [Walk.isPath_def, hp]
    exact hn
  · have := congrArg List.length hp
    simp only [Walk.length_support, List.length_cons] at this
    omega

/-- **Hop principle.** If `x :: l` has `k` distinct entries, consecutive ones adjacent in `G_r`, and
ends at `y ≠ x`, then `xy` is an edge of `G_{r+1}`. -/
theorem adj_succ_of_list {k r : ℕ} {G : SimpleGraph V} {l : List V} {x y : V}
    (hc : List.IsChain (proc k G r).Adj (x :: l)) (hn : (x :: l).Nodup)
    (hy : (x :: l).getLast? = some y) (hk : l.length + 1 = k) (hxy : x ≠ y) :
    (proc k G (r + 1)).Adj x y := by
  rw [proc_succ]
  exact Or.inr ⟨hxy, hasKPath_of_list hc hn hy hk⟩

theorem adj_succ_of_hasKPath {k r : ℕ} {G : SimpleGraph V} {x y : V}
    (h : HasKPath (proc k G r) k x y) (hxy : x ≠ y) : (proc k G (r + 1)).Adj x y := by
  rw [proc_succ]
  exact Or.inr ⟨hxy, h⟩

theorem getLast?_cons_append_singleton :
    ∀ (l : List V) (x y : V), (x :: (l ++ [y])).getLast? = some y
  | [], _, _ => rfl
  | a :: l, x, y => by
    rw [List.cons_append, List.getLast?_cons_cons]
    exact getLast?_cons_append_singleton l a y

theorem getLast?_cons_append_append :
    ∀ (l s : List V) (x y : V), (x :: (l ++ (s ++ [y]))).getLast? = some y
  | [], s, x, y => getLast?_cons_append_singleton s x y
  | a :: l, s, x, y => by
    rw [List.cons_append, List.getLast?_cons_cons]
    exact getLast?_cons_append_append l s a y

theorem nodup_append_of {l₁ l₂ : List V} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hd : ∀ z ∈ l₁, z ∉ l₂) : (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h₂
  | cons a l ih =>
    rw [List.nodup_cons] at h₁
    rw [List.cons_append, List.nodup_cons, List.mem_append]
    exact ⟨fun h => h.elim h₁.1 (hd a (by simp)), ih h₁.2 (fun z hz => hd z (by simp [hz]))⟩

/-! ### Alternating lists -/

/-- `alt [b₁, b₂, …] [a₁, a₂, …] = [b₁, a₁, b₂, a₂, …]` (stops when one list ends). -/
def alt : List V → List V → List V
  | b :: bs, a :: as => b :: a :: alt bs as
  | _, _ => []

theorem mem_alt {z : V} : ∀ {bs as : List V}, z ∈ alt bs as → z ∈ bs ∨ z ∈ as
  | b :: bs, a :: as, h => by
    simp only [alt, List.mem_cons] at h ⊢
    rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · rcases mem_alt h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  | [], _, h => by simp [alt] at h
  | _ :: _, [], h => by simp [alt] at h

theorem length_alt :
    ∀ (bs as : List V), bs.length = as.length → (alt bs as).length = 2 * bs.length
  | [], [], _ => rfl
  | b :: bs, a :: as, h => by
    have := length_alt bs as (by simpa using h)
    simp only [alt, List.length_cons, this]
    omega
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem nodup_alt :
    ∀ (bs as : List V), bs.Nodup → as.Nodup → (∀ z ∈ bs, z ∉ as) → (alt bs as).Nodup
  | b :: bs, a :: as, hb, ha, hd => by
    rw [List.nodup_cons] at hb ha
    have ih := nodup_alt bs as hb.2 ha.2
      (fun z hz hza => hd z (List.mem_cons_of_mem _ hz) (List.mem_cons_of_mem _ hza))
    simp only [alt, List.nodup_cons, List.mem_cons]
    refine ⟨?_, ?_, ih⟩
    · rintro (h | h)
      · exact hd b (by simp) (by simp [h])
      · rcases mem_alt h with h | h
        · exact hb.1 h
        · exact hd b (by simp) (List.mem_cons_of_mem _ h)
    · intro h
      rcases mem_alt h with h | h
      · exact hd a (List.mem_cons_of_mem _ h) (by simp)
      · exact ha.1 h
  | [], _, _, _, _ => by simp [alt]
  | _ :: _, [], _, _, _ => by simp [alt]

/-- In a graph `F` that contains every pair of vertices with different colours: if the `bs` have
the colour opposite to `p` and the `as` have the colour of `p`, then `p, b₁, a₁, b₂, a₂, …` followed
by `suf` is a chain, provided `suf` can follow any vertex with the colour of `p`. -/
theorem isChain_alt {F : SimpleGraph V} (c : V → Bool) (hfull : ∀ p q, c p ≠ c q → F.Adj p q) :
    ∀ (bs as : List V) (p : V) (suf : List V), (∀ b ∈ bs, c b ≠ c p) → (∀ a ∈ as, c a = c p) →
      (∀ q, c q = c p → List.IsChain F.Adj (q :: suf)) →
        List.IsChain F.Adj (p :: (alt bs as ++ suf))
  | b :: bs, a :: as, p, suf, hb, ha, hs => by
    have hbp : c b ≠ c p := hb b (by simp)
    have hap : c a = c p := ha a (by simp)
    simp only [alt, List.cons_append, List.isChain_cons_cons]
    refine ⟨hfull _ _ (Ne.symm hbp), hfull _ _ (by rw [hap]; exact hbp), ?_⟩
    exact isChain_alt c hfull bs as a suf
      (fun b' hb' => by rw [hap]; exact hb b' (List.mem_cons_of_mem _ hb'))
      (fun a' ha' => by rw [hap]; exact ha a' (List.mem_cons_of_mem _ ha'))
      (fun q hq => hs q (by rw [hq, hap]))
  | [], _, p, _, _, _, hs => by simpa [alt] using hs p rfl
  | _ :: _, [], p, _, _, _, hs => by simpa [alt] using hs p rfl

theorem mem_tail {z p : V} {bs as suf : List V} (h : z ∈ p :: (alt bs as ++ suf)) :
    z = p ∨ z ∈ bs ∨ z ∈ as ∨ z ∈ suf := by
  rw [List.mem_cons, List.mem_append] at h
  rcases h with h | h | h
  · exact Or.inl h
  · rcases mem_alt h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem nodup_tail {p : V} {bs as suf : List V} (hb : bs.Nodup) (ha : as.Nodup) (hs : suf.Nodup)
    (hba : ∀ z ∈ bs, z ∉ as) (hbs : ∀ z ∈ bs, z ∉ suf) (has : ∀ z ∈ as, z ∉ suf)
    (hpb : p ∉ bs) (hpa : p ∉ as) (hps : p ∉ suf) : (p :: (alt bs as ++ suf)).Nodup := by
  rw [List.nodup_cons]
  refine ⟨fun h => ?_, nodup_append_of (nodup_alt bs as hb ha hba) hs (fun z hz => ?_)⟩
  · rcases List.mem_append.mp h with h | h
    · rcases mem_alt h with h | h
      · exact hpb h
      · exact hpa h
    · exact hps h
  · rcases mem_alt hz with h | h
    · exact hbs z h
    · exact has z h

/-! ### Choosing distinct vertices -/

/-- A finite set `S` with at least `n + |avoid|` elements contains `n` distinct elements that are
not in the list `avoid`. -/
theorem exists_list_avoid [DecidableEq V] (S : Finset V) (avoid : List V) (n : ℕ)
    (h : n + avoid.length ≤ S.card) :
    ∃ l : List V, l.Nodup ∧ l.length = n ∧ ∀ z ∈ l, z ∈ S ∧ z ∉ avoid := by
  have h1 : n ≤ (S \ avoid.toFinset).card := by
    have h2 := Finset.le_card_sdiff avoid.toFinset S
    have h3 := List.toFinset_card_le avoid
    omega
  obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq h1
  refine ⟨t.toList, t.nodup_toList, by simp [hcard], fun z hz => ?_⟩
  have := ht (Finset.mem_toList.mp hz)
  simpa using this

end Cycbp
