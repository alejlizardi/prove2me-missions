# Lean sources of eleven Prove2Me missions

Lean 4 proofs behind eleven missions on [Prove2Me](https://prove2.me), in one Lake project
(Lean `v4.33.1`, Mathlib `0df444a`). The libraries use no `sorry` and no axioms beyond
`propext`, `Classical.choice` and `Quot.sound`.

| Folder | Mission | Main theorem | Size |
|---|---|---|---|
| `rhomin/` | The longest properly coloured path in the union of two Hamiltonian paths has order log n | `RhoMin.rhoMin_log_bounds`: `⌈log₂(n+1)⌉ ≤ ρ_min(n) ≤ 14 log₂ n` for `n ≥ 2` | 19 files, 3,300 lines |
| `fms1/` | Slow graph bootstrap percolation I: Cycles (Fabian, Morris, Szabó, [arXiv:2308.00498](https://arxiv.org/abs/2308.00498), Theorem 1.2) | `FMS1.maxRunningTime_cycleGraph`: the maximum running time of the `C_k`-process for every `k ≥ 3` and all large `n` | 140 files, 17,500 lines |
| `fms1/FMS1/Cycbp/` | The maximum running time of the `C_k`-bootstrap process for odd `k`, for every `n` | `Cycbp.main_logb`: `M(n) = max((k+1)/2, ⌈log_{k-1}(n + k² − 4k + 2)⌉)` for odd `k ≥ 5`, `n ≥ k` | 25 files, 6,100 lines (part of `fms1/`) |
| `ck-even/` | The maximum running time of the `C_k`-bootstrap process for even `k ≥ 6`, for every `n` | `Cycbp.main_even_logb`: `M(n) = max(k/2 + 1, ⌈log_{k-1}(2n + k² − 5k)⌉)` for even `k ≥ 6`, `n ≥ k` | 19 files, 5,100 lines |
| `ck-even/CycbpEven/Four/` | The maximum running time of the `C_4`-bootstrap process, for every `n` | `Cycbp.main_four_logb`: `M(n) = ⌈log₃(2n − 4)⌉` for `k = 4`, `n ≥ 5`; `Cycbp.maxRunTime_four_four`: `M(4) = 1` | 7 files, 870 lines |
| `rhomin-k/` | Properly coloured paths in the union of `k` Hamiltonian paths: `ρ_min^(k)(n) = Θ(log n)` for every `k ≥ 3` | `RhoMinK.rhoMinK_le_logb`: `ρ_min^(k)(n) ≤ (12·2^k − 4) log₂ n` for `k ≥ 3`, `n ≥ 2`; `RhoMinK.clog_le_rhoMinK`: `⌈log₂(n+1)⌉ ≤ ρ_min^(k)(n)` for `k ≥ 2`, `n ≥ 1` | 25 files, 7,300 lines |
| `kmeans-line/` | The k-means method on a line stops after polynomially many steps | `KMeansLine.thm_main`: every run of Lloyd's method on `n` points of a line with `k` clusters has at most `1 + 2(k−1)·⌊k/2⌋·⌊(n−k+2)²/4⌋` steps, for `n ≥ k ≥ 2` | 21 files, 1,900 lines |
| `dijkstra-three-state/` | The exact worst case of Dijkstra's three-state self-stabilizing ring | `DijkstraThree.thm_exact`: for every `n ≥ 9` the worst-case number of steps is `T(n) = max (11n² − 27n − 8 + a(2n + 17 − 21a))/6` over integers `a ≥ 0` with `3a + 2 ≤ n` and `2a ≡ n − 1 (mod 3)`; `DijkstraThree.thm_conj_false`: the formula conjectured in 2009 fails at `n = 25` | 101 files, 6,300 lines |
| `every-caterpillar/` | Tree bootstrap percolation: every caterpillar on `t` vertices stops within `t − 1` rounds when `n ≥ 2t` | `EveryCaterpillar.thm_main`: `M_T(n) ≤ t − 1` for every caterpillar `T` on `t` vertices (stars included) and every `n ≥ 2t`; `M_{S(1,2)}(n) ≤ 3` for every `n ≥ 7`, where `S(1,2)` is the double star with 1 and 2 leaves, and a single copy of `S(1,2)` with `n − 5` isolated vertices is complete after 2 rounds | 53 files, 5,500 lines |
| `rainbow-example/` | Explicit properly edge-coloured graphs without a rainbow cycle that improve the lower bound for limsup f(n)/(n log2 n) from 3/(2 log2 6) = 0.5802... (2007) to 1/log2 3 = 0.6309..., where f(n) is the largest number of edges. | `RainbowExample.thm_main`: for every $j\ge1$, $f(2\cdot3^j)\ge(2j+1)3^j$, and the explicit graph $G_j$ is simple, $(2j+1)$-regular and properly coloured without a rainbow cycle; $\limsup f(n)/(n\log_2 n)\ge1/\log_2 3$, where $0.6309\le1/\log_2 3<0.6310$, along $n=2\cdot3^j$ and over all $n$; and $f(18)\ge45>c_0\cdot18\cdot\log_2 18$ with $c_0=3/(2\log_2 6)$. | 15 files, 920 lines |
| `nilpotent-directed-cycles/` | Directed Hamiltonian cycles in Cayley digraphs of finite nilpotent groups whose order has `t` prime divisors, all greater than `t` | `NilpotentDirectedCycles.thm_main`: let `G ≠ 1` be a finite nilpotent group whose order has `t` distinct prime divisors, all greater than `t`, and let `T` generate `G`. If some homomorphism `f : G → ℤ/p`, `p` prime, has `f(s) = 1` for all `s ∈ T`, then the Cayley digraph with arcs `g → gs`, `s ∈ T`, has a directed Hamiltonian cycle. The same conclusion holds if `|T|` is the minimum number of generators of `G` | 36 files, 3,800 lines |

`platform/` holds the files exactly as they are on Prove2Me: 64 definition files, 287 theorem
statements and 287 proofs. [`platform/MISSIONS.md`](platform/MISSIONS.md) lists which belong to
which mission. The statement files end in `sorry` by design; each proof file proves the statement
of the same name.

## Dependencies between the folders

- `ck-even/` imports `fms1/`: it reuses the definitions of the process, the long-walk lemmas and the
  lower-bound construction.
- The case `k = 4` lives inside `ck-even/` and imports both `fms1/` and three files of the even case.
- The odd case lives inside `fms1/` because the proof of the Fabian–Morris–Szabó theorem uses it.
- `rhomin/`, `kmeans-line/` and `dijkstra-three-state/` are independent of the others.
- `rhomin-k/` imports `rhomin/` (the floor is proved from the two-colour theorem). It is its own Lake
  package inside this repository, so that its module names stay separate from the main project.
  Besides the mission's theorems (`RhoMinK/Mission.lean`) it holds further proved results that are not
  on Prove2Me: the Through Lemma, a bound `n − ⌊(n−1)/(3k−1)⌋ + 2`, and an earlier `18 log₂² n` bound for `k = 3`.
- `every-caterpillar/` imports `fms1/`: it reuses the definitions of the process and its running time, and the criterion for when a new edge creates a copy.
- `rainbow-example/` is independent of the others.
- `nilpotent-directed-cycles/` is independent of the others.

## Building

```
lake exe cache get
lake build                                  # the seven libraries
lake build Definitions Theorems Solutions   # the platform files
cd rhomin-k && lake build                   # the k-colour library (after the build above)
cd rainbow-example && lake build            # likewise a package of its own
```

## Where the mathematics comes from

- `rhomin/`: A. J. Lizardi, preprint, <https://github.com/alejlizardi/union-two-hamiltonian-paths-log-n>.
- `rhomin-k/`: no paper. The statements and the natural-language proof were produced by AI agents
  (Claude models) in November–December 2026 and formalized directly; no mathematician has refereed
  the natural-language proof. The Lean proof is the check.
- `fms1/`: D. Fabian, P. Morris, T. Szabó, *Slow graph bootstrap percolation I: Cycles*,
  Innovations in Graph Theory 3 (2026), 89–126.
- Odd `k`: A. J. Lizardi, preprint, <https://github.com/alejlizardi/ck-bootstrap-running-time>.
- Even `k`: there is no paper. The statements and a natural-language proof were produced by AI agents
  (Claude models) in December 2026 and formalized directly; the natural-language proof has not been
  refereed, and the Lean proof is the only verification it has had.
- `k = 4`: likewise no paper; produced and formalized the same way in December 2026. The formalization
  corrected one statement of the natural-language proof (a missing parity hypothesis).
- `kmeans-line/`: no paper. The natural-language proof is [`kmeans-line/PROOF.md`](kmeans-line/PROOF.md), written by
  AI agents (Claude models) in December 2026 and formalized directly; no mathematician has refereed it. The
  Lean proof is the check. A model of another family (GPT-6) compared the Lean statements with it.
- `dijkstra-three-state/`: no paper. The natural-language proof is [`dijkstra-three-state/PROOF.md`](dijkstra-three-state/PROOF.md),
  written by AI agents (Claude models) in December 2026 and formalized directly; no mathematician has refereed it. The Lean
  proof is the check. It closes one gap in the text and proves `9 ≤ n ≤ 70` in a different way; see
  [`PROOF_NOTES.md`](dijkstra-three-state/PROOF_NOTES.md). GPT-6 compared the Lean statements with the text, except for two
  supporting theorems added later (`up_small_pot` and `up_small_tab`). The refuted conjecture is from M. Kimoto, T. Tsuchiya, T. Kikuno,
  IEICE Trans. Inf. Syst. E92-D (2009), 1570–1573, [doi:10.1587/transinf.E92.D.1570](https://doi.org/10.1587/transinf.E92.D.1570).
- `every-caterpillar/`: no paper. The natural-language proof is [`every-caterpillar/PROOF.md`](every-caterpillar/PROOF.md), written by AI agents (Claude models) in December 2026; it has not been refereed. The Lean proof is the check. An earlier written argument assumed several other results for the caterpillar bound; this proof is a different one and assumes none. The bound for stars is Lemma 3.1 of D. Fabian, P. Morris, T. Szabó, [arXiv:2311.18786](https://arxiv.org/abs/2311.18786); their Conjecture 8.3, the same bound for all trees, is reported false for `t ≥ 11532` by L. V. H. Le ([Zenodo](https://zenodo.org/records/25184353)), and R. Huang ([Zenodo](https://zenodo.org/records/25319655)) reports trees with maximum running time of order `t²` for all large `t`; neither has been checked here. Related: R. Vasquez, [arXiv:2609.01851](https://arxiv.org/abs/2609.01851), Theorem 9 (double stars from a single copy), and the upper bounds for forests and trees in the same work of Huang.
- `rainbow-example/`: no paper; the proof was written by AI agents (Claude models) in December 2026 and is not refereed; the Lean proof is the check. The earlier bound $\limsup f(n)/(n\log_2 n)\ge c_0$, from products of $K_{3,3}$, is due to [Keevash, Mubayi, Sudakov and Verstraëte (2007)](https://people.maths.ox.ac.uk/keevash/papers/rainbow-turan-full-version.pdf), Proposition 1.6; see also [Alon, Bucić, Sauermann, Zakharov and Zamir](https://arxiv.org/abs/2309.04460), Observations 9.1 and 9.3.
- `nilpotent-directed-cycles/`: no paper. The natural-language proof is [`nilpotent-directed-cycles/PROOF.md`](nilpotent-directed-cycles/PROOF.md), written by AI agents (Claude models) in December 2026; it has not been refereed. The Lean proof is the check. The case `t = 1` is Theorem 6.1 of D. Witte, [J. Combin. Theory Ser. B 40 (1986)](https://doi.org/10.1016/0095-8956(86)90068-7). The case where the differences of `T` generate a `p`-group is Corollary 3.3 of Morris, [arXiv:1103.5293](https://arxiv.org/abs/1103.5293). The lemma on layered digraphs over a `p`-group is Lemma 2.4 of Maghsoudi, Marušič and Miraftab, [arXiv:2611.13415](https://arxiv.org/abs/2611.13415). Not read, only its abstract: Duan and Huang, [On Hamiltonian Property of Cayley Digraphs](https://doi.org/10.1007/s10255-024-1023-9) (2024); overlap with it is not excluded.

The Lean code in all folders was written by AI agents (Claude models) under the direction of
the repository owner.

## Licence

The Lean code in this repository is released under the Apache License 2.0 (see `LICENSE`), the same
licence as Lean and Mathlib. You may use, modify and redistribute it freely, including commercially.
The licence covers the Lean code only, not the papers and preprints listed above.
