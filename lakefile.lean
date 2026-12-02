import Lake
open Lake DSL

package «L0» where
  leanOptions := #[⟨`linter.unusedVariables, false⟩]

@[default_target]
lean_lib «L0» where
  roots := #[`L0]

@[default_target]
lean_exe «l0» where
  root := `Main
