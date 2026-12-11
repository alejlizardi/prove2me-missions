import Definitions.Def_FMS1_Even_Lower_Inv

namespace Cycbp

theorem InSig.add {k : ℕ} {X Y : ℤ} (hX : InSig k X) (hY : InSig k Y) : InSig k (X + Y) := by
  obtain ⟨a, b, rfl⟩ := hX
  obtain ⟨c, d, rfl⟩ := hY
  exact ⟨a + c, b + d, by push_cast; ring⟩

end Cycbp

open Cycbp

theorem solution {k i a c : ℕ} (hk : 4 ≤ k) (h : LInv k i a c) : LInv k (i + 1) a c := by
  obtain ⟨h1, h2⟩ := h
  have hb : ((k : ℤ) - 1) ^ i = (((k - 1) ^ i : ℕ) : ℤ) := by
    push_cast [show 1 ≤ k by omega]; ring
  have hext : InSig k (((k : ℤ) - 1) ^ (i + 1) - ((k : ℤ) - 1) ^ i) :=
    ⟨(k - 1) ^ i, 0, by rw [← hb]; ring⟩
  refine ⟨fun hn => ?_, fun he => ?_⟩
  · obtain ⟨p, q⟩ := h1 hn
    constructor
    · have := p.add hext
      convert this using 1; ring
    · have := q.add hext
      convert this using 1; ring
  · obtain ⟨lam, mu, bet, del, alp, gam, ha, hg, hl, e1, e2⟩ := h2 he
    refine ⟨lam, mu, bet, del, alp, gam, ha, hg, ?_, e1, e2⟩
    have : (k - 1) ^ (i - 1) ≤ (k - 1) ^ (i + 1 - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
