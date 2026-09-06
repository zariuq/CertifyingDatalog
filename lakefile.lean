import Lake
open Lake DSL

package «certifyingDatalog» where
  -- add any package configuration options here


lean_lib «CertifyingDatalog» {
  -- add library configuration options here
}

require mathlib from git
  "https://github.com/leanprover-community/mathlib4"@"0df444a360eaa60ab8c11dca51a86af692955474"

@[default_target]
lean_exe «certifyingDatalog» where
  root:= `Main
