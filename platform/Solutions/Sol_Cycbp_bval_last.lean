import Definitions.Def_Cycbp_ChordBase

open Cycbp
set_option linter.unusedSimpArgs false
open SimpleGraph
universe u

theorem solution : ∀ (bs : List Blk), (∀ b ∈ bs, 1 ≤ b.len) → bs ≠ [] →
    bval bs (btot bs - 1) = blast bs
  | [], _, h => absurd rfl h
  | [b], hl, _ => by
    have := hl b (by simp)
    simp [bval, btot, blast, Blk.last, show b.len - 1 < b.len by omega]
  | b :: b' :: bs, hl, _ => by
    have h1 := hl b (by simp)
    have h2 := hl b' (by simp)
    have ih := solution (b' :: bs) (fun c hc => hl c (List.mem_cons_of_mem _ hc)) (by simp)
    have ht : ¬ (btot (b :: b' :: bs) - 1 < b.len) := by simp only [btot]; omega
    -- port(v4.33.1): `ite_eq_right_of_eq_false _ _ (eq_false ht)` → `if_neg ht` (name absent in older core)
    rw [bval, if_neg ht, show btot (b :: b' :: bs) - 1 - b.len = btot (b' :: bs) - 1 by
      simp only [btot]; omega, ih]
    rfl
