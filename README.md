# taichi — 用证明助手打太极

两个纯 core Lean 4.36.0 的玩票形式化，零 `sorry`，公理审计落在
`{propext, Quot.sound, Classical.choice}` 白名单内。

## Landauer.lean — 遗忘的代价

用证明助手打一套太极，顺手把「擦掉一个比特至少要产生多少热」写成定理。
Landauer 原理作为显式假设公理化（统计力学已有教科书级推导，不重证），
12 条定理推演出：擦除耗散下界、热库熵增下界、总熵不减、耗散对比特数单调。

> 遗忘是有代价的，而且这个代价有下界——现在这个下界是机器核验的。

## MonJudge.lean — 一个不会冤枉好人的卡死检测器

LLM 陷入循环输出时，能不能用一个数学上可靠的规则判定「它锁死了」？
本文件把 dwell 判据做成可判定骨架：周期签名（p∈[1,8] 的 4-gram 重复段）
在有限窗口内 Bool 可枚举，并证明：

- **无漏判**（`detect_no_miss`）：凡满足 dwell 判据的轨迹，检测器必触发；
- **无虚发**（`detect_iff`）：规则触发当且仅当签名在场，没有独立误报路径；
- **有限可判定**：签名谓词的 Bool 决定程序即 Decidable 实例。

> 一个检测器，漏报为零有证明，误报路径为零也有证明。

## What this is / Not claimed

- **是**：两个自足的小形式化练习，纯 core（不依赖 Mathlib），`lean` 直接编译通过。
- **不是**：物理证明（Landauer 是公理化假设，非推导）；独立监控理论
  （runtime verification 是成熟领域，本仓库只做自家判据的可判定骨架）。

## 验证

```
lean T0pi/Landauer.lean
lean T0pi/MonJudge.lean
```

需要 Lean 4.36.0（见 `lean-toolchain`）。无外部依赖。

## License

MIT


License: MIT. To cite, see CITATION.cff (the "Cite this repository" button).
