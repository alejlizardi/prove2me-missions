import Definitions.Def_FMS1_Even_Upper_NonBip_Fold

/-!
# Support `evn.rep_sum`: on a shortest odd walk all repeated pairs are mirror images about one centre

If `u p = u q` (`p < q ≤ L`) and `u p' = u q'` (`p' < q' ≤ L`) on a shortest odd walk, then
`p + q = p' + q'`. (Replaces the extremal argument of Claim 6.7, l.933–966.) Cases for `p < p'`
(`evn.rep_odd` gives odd differences): disjoint `q ≤ p'`: cut both loops, an odd shorter walk; crossing
`p' < q < q'`: `u 0 … u p (= u q), u (q−1), …, u p' (= u q'), u (q'+1), …, u L` is odd and shorter; nested
`q' < q`: the pieces `u p … u p'` and `u q' … u q` join the same two vertices with lengths of equal parity,
and replacing the longer by the reverse of the shorter gives a shorter odd walk unless `p' − p = q − q'`;
`q = q'` (with `p ≠ p'`) or `p = p'` (with `q ≠ q'`) contradict `evn.rep_odd`.
-/

namespace Cycbp

universe u

namespace RepSumAux

variable {V : Type u}

/-- Walk forward `u 0 … u i`, then (since `u i = u j`) backward `u j, u (j-1), …, u k`, then (since
`u k = u m`) forward `u m, …`. -/
def spliceFn (u : ℕ → V) (i j k m : ℕ) : ℕ → V := fun t =>
  if t ≤ i then u t else if t ≤ i + (j - k) then u (j + i - t) else u (t + m - (i + (j - k)))

end RepSumAux

end Cycbp
