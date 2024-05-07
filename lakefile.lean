import Lake
open Lake DSL

package «CO739» where
  -- add package configuration options here

lean_lib «CO739» where
  -- add library configuration options here

@[default_target]
lean_exe «co739» where
  root := `Main
