# Where the Lean proof differs from PROOF.md

No claim of `PROOF.md` changed. The programs and data files it names (`identities.py`, `rel1.cpp`, `dp.py`,
`dp_9_70.txt` and others) are not in this repository, and the Lean proof does not use them.

1. **Section 2, phase 3.** The construction needs the remaining L's to be packed at the right end. The text does not
   say so. It is true after phase 2 and is preserved, and the Lean lemmas state it.
2. **Lemma 1.** Section 6 also uses the converse, which the text does not state. Lean proves an equivalence
   (`legit_iff_word`).
3. **Section 5.** The Lean version of Proposition 4 holds from `N = 8` on; the text assumes `N ≥ 70`. For small `N` the case
   `u ≥ 2` of 5.3 and the last case of 5.4 need slightly sharper estimates.
4. **Section 5.3, B with `s = 0`, cases `u = 1` and `u = 0`: a gap.** The text overlooks that the cost `2N + 3h − 3q + 1` can
   be negative. The difference `C_3 − C_0 = 9m` makes up for it (`DijkstraThree/Pot/P4B0.lean`).
5. **Section 8, `9 ≤ n ≤ 70`: a different proof.** Lean does not use the recursion of Section 8 or Lemma 7. It uses the potential
   of Section 4, with the coefficient `3/5` replaced by `7/10` at `n = 28` and by `16/25` at `n = 39, 42, 45`, and a table of
   integers checked by Lean's kernel at `n = 10, 11, 13, 16, 19, 22, 25`.
