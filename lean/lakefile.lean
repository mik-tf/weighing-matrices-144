import Lake
open Lake DSL

package gs_witness where
  leanOptions := #[⟨`autoImplicit, false⟩]

-- Mathlib pin (tag v4.36.0).
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

@[default_target] lean_lib GSW where
  globs := #[.submodules `GSW]
