import Lake
open Lake DSL

/-!
The k-colour library `RhoMinK` (k ≥ 3 Hamiltonian paths). It is a separate Lake package inside the
repository: it imports the two-colour library `RhoMinLean` from the parent package and uses the
parent's Mathlib (`packagesDir`), so nothing is downloaded twice. Build the parent first.
-/

package «rhomin-k» where
  leanOptions := #[⟨`autoImplicit, false⟩]
  packagesDir := ".." / ".lake" / "packages"

require «prove2me-missions» from ".."

@[default_target]
lean_lib «RhoMinK» where
  globs := #[.andSubmodules `RhoMinK]
