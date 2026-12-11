# Lean sources of five Prove2Me missions

Lean 4 proofs behind five missions on [Prove2Me](https://prove2.me), in one Lake project
(Lean `v4.33.1`, Mathlib `0df444a`). The libraries use no `sorry` and no axioms beyond
`propext`, `Classical.choice` and `Quot.sound`.

| Folder | Mission | Main theorem | Size |
|---|---|---|---|
| `rhomin/` | The longest properly coloured path in the union of two Hamiltonian paths has order log n | `RhoMin.rhoMin_log_bounds`: `⌈log₂(n+1)⌉ ≤ ρ_min(n) ≤ 14 log₂ n` for `n ≥ 2` | 19 files, 3,300 lines |
| `fms1/` | Slow graph bootstrap percolation I: Cycles (Fabian, Morris, Szabó, [arXiv:2308.00498](https://arxiv.org/abs/2308.00498), Theorem 1.2) | `FMS1.maxRunningTime_cycleGraph`: the maximum running time of the `C_k`-process for every `k ≥ 3` and all large `n` | 140 files, 17,500 lines |
| `fms1/FMS1/Cycbp/` | The maximum running time of the `C_k`-bootstrap process for odd `k`, for every `n` | `Cycbp.main_logb`: `M(n) = max((k+1)/2, ⌈log_{k-1}(n + k² − 4k + 2)⌉)` for odd `k ≥ 5`, `n ≥ k` | 25 files, 6,100 lines (part of `fms1/`) |
| `ck-even/` | The maximum running time of the `C_k`-bootstrap process for even `k ≥ 6`, for every `n` | `Cycbp.main_even_logb`: `M(n) = max(k/2 + 1, ⌈log_{k-1}(2n + k² − 5k)⌉)` for even `k ≥ 6`, `n ≥ k` | 19 files, 5,100 lines |
| `ck-even/CycbpEven/Four/` | The maximum running time of the `C_4`-bootstrap process, for every `n` | `Cycbp.main_four_logb`: `M(n) = ⌈log₃(2n − 4)⌉` for `k = 4`, `n ≥ 5`; `Cycbp.maxRunTime_four_four`: `M(4) = 1` | 7 files, 870 lines |

`platform/` holds the files exactly as they are on Prove2Me: 32 definition files, 236 theorem
statements and 236 proofs. [`platform/MISSIONS.md`](platform/MISSIONS.md) lists which belong to
which mission. The statement files end in `sorry` by design; each proof file proves the statement
of the same name.

## Dependencies between the folders

- `ck-even/` imports `fms1/`: it reuses the definitions of the process, the long-walk lemmas and the
  lower-bound construction.
- The case `k = 4` lives inside `ck-even/` and imports both `fms1/` and three files of the even case.
- The odd case lives inside `fms1/` because the proof of the Fabian–Morris–Szabó theorem uses it.
- `rhomin/` is independent of the others.

## Building

```
lake exe cache get
lake build                                  # the three libraries
lake build Definitions Theorems Solutions   # the platform files
```

## Where the mathematics comes from

- `rhomin/`: A. J. Lizardi, preprint, <https://github.com/alejlizardi/union-two-hamiltonian-paths-log-n>.
- `fms1/`: D. Fabian, P. Morris, T. Szabó, *Slow graph bootstrap percolation I: Cycles*,
  Innovations in Graph Theory 3 (2026), 89–126.
- Odd `k`: A. J. Lizardi, preprint, <https://github.com/alejlizardi/ck-bootstrap-running-time>.
- Even `k`: there is no paper. The statements and a natural-language proof were produced by AI agents
  (Claude models) in December 2026 and formalized directly; the natural-language proof has not been
  refereed, and the Lean proof is the only verification it has had.
- `k = 4`: likewise no paper; produced and formalized the same way in December 2026. The formalization
  corrected one statement of the natural-language proof (a missing parity hypothesis).

The Lean code in all folders was written by AI agents (Claude models) under the direction of
the repository owner.

## Licence

The Lean code in this repository is released under the Apache License 2.0 (see `LICENSE`), the same
licence as Lean and Mathlib. You may use, modify and redistribute it freely, including commercially.
The licence covers the Lean code only, not the papers and preprints listed above.
