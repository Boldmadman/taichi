/- 监控器 dwell 判别判据的可判定化：Lean 形式化
   主张边界：循环检测 / 运行时验证（runtime verification）为成熟领域；
   本文件主张仅限「dwell 判据的可判定骨架」，不另立独立监控理论。

对象：监控器三组件（窗口熵预警 / dwell 判别 / switch 恢复动力学）中
dwell 判别的可判定骨架。轨迹 = 有限 token 列表（Nat 承载）；周期签名 =
周期 p∈[1,8] 的 4 周期重复段（4-gram 口径）。

本文件给出 Bool 级枚举器与 Prop↔Bool 双向定理：签名谓词在有限窗口内
可判定枚举（无无穷前瞻）。dwell 以状态步数计；转移时间坐标不在本文件范围内。 -/

namespace MonJudge

/-- 周期段谓词：从 s 起 len 长度内逐周期重复（getD 承载，越界读 0）。 -/
def PeriodicSeg (tr : List Nat) (p s len : Nat) : Prop :=
  ∀ j, j + p < len → tr.getD (s + j) 0 = tr.getD (s + j + p) 0

/-- 周期段的 Bool 枚举器：界检查 + 逐点比较（有限窗口，无前瞻）。 -/
def checkSeg (tr : List Nat) (p s len : Nat) : Bool :=
  decide (s + len ≤ tr.length) &&
  ((List.range (len - p)).all fun j =>
    Nat.beq (tr.getD (s + j) 0) (tr.getD (s + j + p) 0))

/-- 循环签名（4-gram 口径）：存在起点 s，使 4p 长度段周期 p 重复且在窗内。 -/
def LoopSigned (tr : List Nat) (p : Nat) : Prop :=
  ∃ s, s + 4 * p ≤ tr.length ∧ PeriodicSeg tr p s (4 * p)

/-- 签名扫描器：起点全枚举（有限）。 -/
def loopScan (tr : List Nat) (p : Nat) : Bool :=
  (List.range (tr.length + 1)).any fun s => checkSeg tr p s (4 * p)

/-- dwell 判据（Prop）：存在周期 p∈[1,8]、长度 ≥ D 的周期段。 -/
def dwellGE (tr : List Nat) (D : Nat) : Prop :=
  ∃ p s, 1 ≤ p ∧ p ≤ 8 ∧ s + D ≤ tr.length ∧ PeriodicSeg tr p s D

/-- dwell 判据的 Bool 枚举器。 -/
def dwellScan (tr : List Nat) (D : Nat) : Bool :=
  (List.range 8).any fun i =>
    (List.range (tr.length + 1)).any fun s => checkSeg tr (i + 1) s D

/-- 判锁死规则：任一周期 p∈[1,8] 的签名在场即判锁死。 -/
def detect (tr : List Nat) : Bool :=
  (List.range 8).any fun i => loopScan tr (i + 1)

/- ---------- checkSeg 与 PeriodicSeg 双向 ---------- -/

theorem checkSeg_of_periodic {tr : List Nat} {p s len : Nat}
    (h : PeriodicSeg tr p s len) (hb : s + len ≤ tr.length) :
    checkSeg tr p s len = true := by
  rw [checkSeg, Bool.and_eq_true]
  refine ⟨decide_eq_true_iff.mpr hb, List.all_eq_true.mpr fun j hj => ?_⟩
  have hjlt : j < len - p := List.mem_range.mp hj
  rw [h j (by omega)]
  exact Nat.beq_refl _

theorem periodic_of_checkSeg {tr : List Nat} {p s len : Nat}
    (h : checkSeg tr p s len = true) :
    s + len ≤ tr.length ∧ PeriodicSeg tr p s len := by
  rw [checkSeg, Bool.and_eq_true] at h
  refine ⟨decide_eq_true_iff.mp h.1, fun j hj => ?_⟩
  have hmem : j ∈ List.range (len - p) := List.mem_range.mpr (by omega)
  exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h.2 j hmem)

/- ---------- loopScan 与 LoopSigned 双向 ---------- -/

theorem loopScan_iff {tr : List Nat} {p : Nat} :
    loopScan tr p = true ↔ LoopSigned tr p := by
  constructor
  · intro h
    rw [loopScan, List.any_eq_true] at h
    obtain ⟨s, hs, hchk⟩ := h
    have ⟨hb, hper⟩ := periodic_of_checkSeg hchk
    exact ⟨s, hb, hper⟩
  · intro ⟨s, hb, hper⟩
    rw [loopScan, List.any_eq_true]
    refine ⟨s, List.mem_range.mpr (by omega), ?_⟩
    exact checkSeg_of_periodic hper hb

/- ---------- dwellScan 与 dwellGE 双向 ---------- -/

theorem dwellScan_iff {tr : List Nat} {D : Nat} :
    dwellScan tr D = true ↔ dwellGE tr D := by
  constructor
  · intro h
    rw [dwellScan, List.any_eq_true] at h
    obtain ⟨i, hi, hinner⟩ := h
    rw [List.any_eq_true] at hinner
    obtain ⟨s, hs, hchk⟩ := hinner
    have hi8 : i < 8 := List.mem_range.mp hi
    have ⟨hb, hper⟩ := periodic_of_checkSeg hchk
    exact ⟨i + 1, s, by omega, by omega, hb, hper⟩
  · intro ⟨p, s, hp1, hp8, hb, hper⟩
    rw [dwellScan, List.any_eq_true]
    refine ⟨p - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [List.any_eq_true]
    refine ⟨s, List.mem_range.mpr (by omega), ?_⟩
    rw [show p - 1 + 1 = p from by omega]
    exact checkSeg_of_periodic hper hb

/- ---------- 无漏判（soundness）：dwell 判据在场则判锁死规则必触发 ---------- -/

theorem periodic_prefix {tr : List Nat} {p s D : Nat} (h : PeriodicSeg tr p s D)
    (h4 : 4 * p ≤ D) : PeriodicSeg tr p s (4 * p) := by
  intro j hj
  exact h j (by omega)

/-- 桥接定理：dwell 判据的见证（周期 p、段长 ≥ D 且 4p ≤ D）蕴含循环签名在场。 -/
theorem dwellGE_loopSigned {tr : List Nat} {D p s : Nat}
    (_hp1 : 1 ≤ p) (_hp8 : p ≤ 8) (h4 : 4 * p ≤ D) (hb : s + D ≤ tr.length)
    (hper : PeriodicSeg tr p s D) : LoopSigned tr p :=
  ⟨s, by omega, periodic_prefix hper h4⟩

/-- 无漏判定理：dwell 判据见证在场（周期 p∈[1,8]、段长 ≥ D 且 4p ≤ D）则判锁死规则触发。
    凡满足 dwell 判据的轨迹，有限窗口枚举器必检出，无漏判。 -/
theorem detect_no_miss {tr : List Nat} {D p s : Nat}
    (hp1 : 1 ≤ p) (hp8 : p ≤ 8) (h4 : 4 * p ≤ D) (hb : s + D ≤ tr.length)
    (hper : PeriodicSeg tr p s D) : detect tr = true := by
  have hls : LoopSigned tr p := dwellGE_loopSigned hp1 hp8 h4 hb hper
  rw [detect, List.any_eq_true]
  refine ⟨p - 1, List.mem_range.mpr (by omega), ?_⟩
  rw [show p - 1 + 1 = p from by omega]
  exact loopScan_iff.mpr hls

/-- 检测器完备性：规则触发当且仅当某周期 p∈[1,8] 的签名在场（无独立虚发路径）。 -/
theorem detect_iff {tr : List Nat} :
    detect tr = true ↔ ∃ p, 1 ≤ p ∧ p ≤ 8 ∧ LoopSigned tr p := by
  constructor
  · intro h
    rw [detect, List.any_eq_true] at h
    obtain ⟨i, hi, hls⟩ := h
    have hi8 : i < 8 := List.mem_range.mp hi
    exact ⟨i + 1, by omega, by omega, loopScan_iff.mp hls⟩
  · intro ⟨p, hp1, hp8, hls⟩
    rw [detect, List.any_eq_true]
    refine ⟨p - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [show p - 1 + 1 = p from by omega]
    exact loopScan_iff.mpr hls

/- ---------- 有限可判定（decidable 实例） ---------- -/

/-- dwell 判据在有限轨迹上可判定：dwellScan 是其 Bool 决定程序。 -/
instance instDecidableDwellGE (tr : List Nat) (D : Nat) :
    Decidable (dwellGE tr D) := by
  by_cases h : dwellScan tr D = true
  · exact isTrue (dwellScan_iff.mp h)
  · exact isFalse fun hge => h (dwellScan_iff.mpr hge)

/-- 循环签名在有限窗口上可判定：loopScan 是其 Bool 决定程序。 -/
instance instDecidableLoopSigned (tr : List Nat) (p : Nat) :
    Decidable (LoopSigned tr p) := by
  by_cases h : loopScan tr p = true
  · exact isTrue (loopScan_iff.mp h)
  · exact isFalse fun hls => h (loopScan_iff.mpr hls)

/-- 判别规则「dwell ≥ D ∧ LoopSigned ⟹ 判锁死」：前件可判定（实例见上），
    规则触发为 Bool 枚举，且无漏判（detect_no_miss）。 -/
theorem judge_no_miss {tr : List Nat} {D : Nat} (_h : dwellGE tr D)
    (hls : ∃ p, 1 ≤ p ∧ p ≤ 8 ∧ LoopSigned tr p) : detect tr = true :=
  detect_iff.mpr hls

end MonJudge

/- 验收注记：
   - 无漏判 = detect_no_miss：dwell 见证（周期 p∈[1,8]、段长 ≥ D 且 4p ≤ D）则 detect = true。
   - 有限可判定 = instDecidableDwellGE / instDecidableLoopSigned：签名谓词经
     checkSeg/loopScan/dwellScan 有限枚举，无无穷前瞻。
   - 补全口径 = detect_iff：规则触发当且仅当签名在场（检测器无独立虚发路径）。
   - dwell 以状态步数计；转移时间坐标不在本文件范围内。 -/
