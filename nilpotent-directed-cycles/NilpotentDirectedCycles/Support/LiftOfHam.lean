import NilpotentDirectedCycles.Defs.HamCycle
import NilpotentDirectedCycles.Defs.Lift

/-! The data of the lifting lemma from a Hamiltonian cycle of the quotient. -/

namespace NilpotentDirectedCycles

/-- If `L(K / H; C mod H)` has a directed Hamiltonian cycle, then representatives and labels can be
chosen along it: the data `LiftData A C H` of Lemma 1 exist. -/
theorem exists_liftData {K : Type*} [Group K] [Finite K] {m : ℕ} [NeZero m] {A C : ZMod m → Set K}
    (hC : ∀ i, (C i).Nonempty) (hCA : ∀ i, C i ⊆ A i) (H : Subgroup K) [H.Normal]
    (h : HasHamCycle (layeredDigraph (layersMod C H))) : Nonempty (LiftData A C H) := by
  unfold HasHamCycle at h
  rw [Nat.card_prod, Nat.card_zmod] at h
  obtain ⟨c, hc, hadj⟩ := h
  choose rep hrep using fun n => QuotientGroup.mk_surjective (c n).2
  have hlab : ∀ n, ∃ a ∈ C (c n).1, (c (n + 1)).2 = (c n).2 * (a : K ⧸ H) := by
    intro n
    obtain ⟨-, _, ⟨a, ha, rfl⟩, h⟩ := hadj n
    exact ⟨a, ha, h⟩
  choose lab hlabC hlabs using hlab
  have hpair : (fun n => ((c n).1, (rep n : K ⧸ H))) = c := funext fun n => Prod.ext rfl (hrep n)
  exact ⟨{ nonempty := hC
           subset := hCA
           idx := fun n => (c n).1
           rep := rep
           lab := lab
           bijective := by rw [hpair]; exact hc
           adj := fun n => by rw [hrep, hrep]; exact hadj n
           lab_mem := hlabC
           rep_succ := fun n => by rw [hrep, hrep]; exact hlabs n }⟩

end NilpotentDirectedCycles
