import DijkstraThree.Upper.PotShort
import DijkstraThree.Pot.QLemmas
import DijkstraThree.Pot.P4Move
import DijkstraThree.Pot.P4D
import DijkstraThree.Pot.P4Front
import DijkstraThree.Pot.P4F
import DijkstraThree.Pot.P4B0

namespace DijkstraThree.Up

/-- Proposition 4 as `GoodPot`: the explicit `F` with coefficient `β`, for `N ≥ 8`. -/
theorem up_good_pot (β : ℚ) (N : ℤ) (hβ : 3 / 5 ≤ β) (hβ' : β ≤ 7 / 10) (hN : 8 ≤ N)
    (hF : Pot.FIneq β N) : GoodPot N (Pot.F β N) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := up_pot_short β N hβ' hN
  have key : ∀ τ q h ζ τ' q' h' ζ' : ℤ, ∀ k : ℚ, IsSt N τ q h → IsSt N τ' q' h' →
      (Pot.FLe β N τ' q' h' ζ' (Pot.F β N τ' q' h' ζ') →
        Pot.FLe β N τ q h ζ (k + Pot.F β N τ' q' h' ζ')) →
      Pot.F β N τ q h ζ ≤ k + Pot.F β N τ' q' h' ζ' := by
    intro τ q h ζ τ' q' h' ζ' k s s' H
    exact (Pot.fLe_iff β N τ q h ζ _ s.1 s.2.2.1 s.2.2.2.1).1
      (H ((Pot.fLe_iff β N τ' q' h' ζ' _ s'.1 s'.2.2.1 s'.2.2.2.1).2 le_rfl))
  refine { mono := ?_, A_half := ?_, A_full := ?_, C := ?_, D := ?_, E := ?_, F := ?_, B0 := ?_, frontC := ?_, frontA := ?_, frontDL := ?_, frontDR := ?_, q0 := ?_, RR := p2, LR := p3, three := p4, RLRR := p5 }
  · intro τ q h ζ ζ' s r r' h1
    simpa using key τ q h ζ τ q h ζ' 0 s s (Pot.p4_move β _ _ _ _ _ _ _ _ h1 le_rfl)
  · intro τ q h ζ ζ' s r s' r' h1
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := id s
    simpa using key _ _ _ ζ _ _ _ ζ' 0 s s' (Pot.p4_A_half β _ _ _ _ _ _ _ _ hβ hβ' a1 a2 a3 a4 a5 h1 le_rfl)
  · intro τ q h z s h0 r s' r'
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := id s
    exact key _ _ _ _ _ _ _ _ _ s s' (Pot.p4_A_full β _ _ _ _ z _ _ hβ hβ' a1 a2 a3 a4 a5 (by have := r.2.1; omega) le_rfl)
  · intro τ q h ζ ζ' s r s' r' h1
    exact key _ _ _ _ _ _ _ _ _ s s' (Pot.p4_C β _ _ _ _ _ _ _ _ s.1 h1 le_rfl)
  · intro τ q h ζ ζ' s r s' r' h1
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := id s
    exact key _ _ _ _ _ _ _ _ _ s s' (Pot.p4_D β _ _ _ _ _ _ _ _ hβ hβ' a1 a2 (by have := s'.2.2.1; omega) a4 a5 h1 le_rfl)
  · intro τ q h ζ s r s' r'
    simpa using key _ _ _ ζ _ _ _ _ 0 s s' (Pot.p4_E β _ _ _ _ _ _ _ _ le_rfl le_rfl)
  · intro τ q h ζ ζ' ht s r s' r' h1
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := id s
    exact key _ _ _ _ _ _ _ _ _ s s' (Pot.p4_F β _ _ _ _ _ _ _ _ hF ht (by have := s'.2.2.1; omega) a4 a5 h1 le_rfl)
  · intro q h ζ ζ' s r s' r' h1
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := id s
    exact key _ _ _ _ _ _ _ _ _ s s' (Pot.p4_B0 β _ _ _ _ _ _ _ hβ hβ' hN a3 a4 a5 (by have := r.1; omega) h1 r'.2.1 le_rfl)
  · intro τ q h ζ z s r h1 h2 h3 h4 s' r'
    have e : min (2 * z) (ζ + τ - τ) = ζ := by omega
    have := key τ q h (min (2 * z) (ζ + τ - τ)) _ _ _ ζ _ s s' (Pot.p4_frontC β _ _ _ _ (ζ + τ) z _ _ _ hβ h1 s.2.1 (by omega) h3
      (by have := s'.2.2.1; omega) (by omega) le_rfl)
    rwa [e] at this
  · intro τ q h ζ ζ' ht s r s' r' h1
    exact key _ _ _ _ _ _ _ _ _ s s' (Pot.p4_frontA β _ _ _ _ _ _ _ _ hβ s.1 ht s.2.2.2.1 (by have := s'.2.2.2.2.1; omega) h1 le_rfl)
  · intro τ q h ζ ζ' ht s r s' r' h1
    exact key _ _ _ _ _ _ _ _ _ s s' (Pot.p4_frontDL β _ _ _ _ _ _ _ _ hβ s.2.2.1 s.2.2.2.1 h1 le_rfl)
  · intro τ q h ζ ζ' s r s' r' h1
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := id s
    exact key _ _ _ _ _ _ _ _ _ s s' (Pot.p4_frontDR β _ _ _ _ _ _ _ _ hβ hβ' a1 a2 (by have := s'.2.2.1; omega) a4 a5 h1 le_rfl)
  · intro τ h s
    exact p1 τ h s.1 s.2.2.2.1

end DijkstraThree.Up
