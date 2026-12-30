import Lake
open Lake DSL

package «prove2me-missions» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "0df444a360eaa60ab8c11dca51a86af692955474"

-- The Lean libraries the missions were generated from, one folder per mission.
@[default_target]
lean_lib «RhoMinLean» where
  srcDir := "rhomin"
@[default_target]
lean_lib «FMS1» where
  srcDir := "fms1"
@[default_target]
lean_lib «CycbpEven» where
  srcDir := "ck-even"
@[default_target]
lean_lib «KMeansLine» where
  srcDir := "kmeans-line"
@[default_target]
lean_lib «DijkstraThree» where
  srcDir := "dijkstra-three-state"
@[default_target]
lean_lib «EveryCaterpillar» where
  srcDir := "every-caterpillar"
@[default_target]
lean_lib «NilpotentDirectedCycles» where
  srcDir := "nilpotent-directed-cycles"

-- The files as they are on Prove2Me (`lake build Definitions Theorems Solutions`).
lean_lib «Definitions» where
  srcDir := "platform"
  globs := #[.submodules `Definitions]
lean_lib «Theorems» where
  srcDir := "platform"
  globs := #[.submodules `Theorems]
lean_lib «Solutions» where
  srcDir := "platform"
  globs := #[.submodules `Solutions]
