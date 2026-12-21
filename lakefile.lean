import Lake
open Lake DSL

package «taichi» where
  -- 纯 core，无外部依赖

@[default_target]
lean_lib «T0pi» where
  -- 两个自足文件：Landauer.lean 与 MonJudge.lean
