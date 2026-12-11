import FMS1.Support.Even.Lower.Inv

/-!
# Support `evl.inv_mono`: the invariant `LInv` is monotone in the time

`LInv k i a c → LInv k (i+1) a c`: `A_i ⊆ A_{i+1}` since `(k−1)^{i+1} − (k−1)^i = (k−2)(k−1)^i`,
and `(k−1)^(i−1) ≤ (k−1)^i`.
-/

namespace Cycbp

theorem linv_mono {k i a c : ℕ} (hk : 4 ≤ k) (h : LInv k i a c) : LInv k (i + 1) a c := by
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

end Cycbp
