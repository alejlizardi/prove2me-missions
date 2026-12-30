import Lake
open Lake DSL

/-!
Explicit properly edge-coloured graphs without a rainbow cycle that improve the lower bound for limsup f(n)/(n log2 n) from 3/(2 log2 6) = 0.5802... (2007) to 1/log2 3 = 0.6309..., where f(n) is the largest number of edges.. A Lake package of its own inside the repository, like `rhomin-k/`: it imports libraries of the parent package and
uses the parent's Mathlib (`packagesDir`), so nothing is downloaded twice. Build the parent first.
-/

package «rainbow-example» where
  leanOptions := #[⟨`autoImplicit, false⟩]
  packagesDir := ".." / ".lake" / "packages"

require «prove2me-missions» from ".."

@[default_target]
lean_lib «RainbowExample» where
  srcDir := "."

@[default_target]
lean_lib «PerryRainbow» where
  srcDir := "."
