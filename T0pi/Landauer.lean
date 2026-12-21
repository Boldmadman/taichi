/- Lean 太极循环练习：Landauer 原理的公理化与熵增推演
   定位：练习，非物理证明。Landauer 原理作为显式假设公理化
   （统计力学已有教科书级推导路线，此处不引用、不重证）。
   单位约定：自然单位，k_B 并入常数 k；ln2 取有理代表 c = 693/1000。
   熵增推演取乘法形式（Q ≥ T·(n·k·c)），避免 core Rat 缺失的除法序引理。 -/

namespace LandauerTaichi

/-- ln2 的有理代表（0 < c < 1，ln2 ≈ 0.693） -/
def c : Rat := 693 / 1000

theorem c_pos : 0 < c := by
  have h : c = 693 * (1000 : Rat)⁻¹ := rfl
  rw [h]
  exact Rat.mul_pos (by decide) (Rat.inv_pos.mpr (by decide))

theorem c_lt_one : c < 1 := by
  have h : c = 693 / 1000 := rfl
  rw [h, Rat.div_lt_iff' (by decide : (0:Rat) < 1000), Rat.mul_one]
  decide

/-- AC 工具引理：乘法左交换 -/
theorem mul_left_comm' (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [Rat.mul_comm a (b * c), Rat.mul_assoc b c a, Rat.mul_comm c a]

/-- AC 工具引理：前两因子交换 -/
theorem mul_swap (a b c : Rat) : a * b * c = b * a * c := by
  rw [Rat.mul_comm a b]

/-- Landauer 最小耗散：温度 T（T ≥ 0）下擦除 n 比特的下界 k·T·n·c -/
def landauerCost (k T : Rat) (n : Nat) : Rat := k * T * (n : Rat) * c

/-- Landauer 假设（显式公理化，非物理证明）：实际擦除耗散 Q 满足下界 -/
def LandauerOK (k : Rat) (Q : Rat → Nat → Rat) : Prop :=
  ∀ T n, 0 ≤ T → Q T n ≥ landauerCost k T n

/-- 一致性检查：公理化可满足——最小耗散函数自身满足假设 -/
theorem minimal_ok (k : Rat) : LandauerOK k (landauerCost k) :=
  fun _T _n _ => Rat.le_refl

/-- 耗散的线性形式改写：k·T·n·c = n·(k·T·c) -/
theorem cost_eq_linear (k T : Rat) (n : Nat) :
    k * T * (n : Rat) * c = (n : Rat) * (k * T * c) := by
  calc k * T * (n : Rat) * c = (n : Rat) * (k * T) * c := by
        rw [Rat.mul_comm (k * T) (n : Rat)]
    _ = (n : Rat) * (k * T * c) := Rat.mul_assoc (n : Rat) (k * T) c

/-- 耗散的热库形式改写：k·T·n·c = T·(n·k·c) -/
theorem cost_eq_bath (k T : Rat) (n : Nat) :
    k * T * (n : Rat) * c = T * ((n : Rat) * k * c) := by
  rw [Rat.mul_comm k T, Rat.mul_assoc T k (n : Rat), Rat.mul_assoc T (k * (n : Rat)) c,
    mul_swap k (n : Rat) c]

/-- 推演 1：n 比特擦除的耗散线性下界（n·k·T·c 形式） -/
theorem cost_linear {k : Rat} {Q : Rat → Nat → Rat} (hQ : LandauerOK k Q)
    (T : Rat) (n : Nat) (hT : 0 ≤ T) : Q T n ≥ (n : Rat) * (k * T * c) := by
  rw [← cost_eq_linear]
  exact hQ T n hT

/-- 推演 2：热库熵增下界 ΔS_bath = Q/T ≥ n·k·c（T > 0，乘法形式 Q ≥ T·n·k·c） -/
theorem bathEntropy {k : Rat} {Q : Rat → Nat → Rat} (hQ : LandauerOK k Q)
    (T : Rat) (n : Nat) (hT : 0 < T) : Q T n ≥ T * ((n : Rat) * k * c) := by
  rw [← cost_eq_bath]
  exact hQ T n (Rat.le_of_lt hT)

/-- 系统熵降封顶（显式假设）：初始不确定度 d 比特，擦除后系统熵降 ≤ k·d·c -/
def sysEntropyDrop (k d : Rat) : Rat := k * d * c

/-- 推演 3：总熵（热库 + 系统）不减少：T·(k·d·c) ≤ Q（乘法形式），
    热库熵增 ≥ 系统熵降（d ≤ n 封顶） -/
theorem totalEntropyNonneg {k : Rat} {Q : Rat → Nat → Rat} (hQ : LandauerOK k Q)
    (T : Rat) (n : Nat) (d : Rat) (hk : 0 < k) (hT : 0 < T) (hd : d ≤ (n : Rat)) :
    T * (k * d * c) ≤ Q T n := by
  have h : Q T n ≥ T * ((n : Rat) * k * c) := by
    rw [← cost_eq_bath]
    exact hQ T n (Rat.le_of_lt hT)
  have hkc : 0 ≤ k * c := Rat.le_of_lt (Rat.mul_pos hk c_pos)
  have h1 : (n : Rat) * k * c ≥ k * d * c := by
    rw [Rat.mul_assoc (n : Rat) k c, mul_swap k d c, Rat.mul_assoc d k c]
    exact Rat.mul_le_mul_of_nonneg_right hd hkc
  have h2 : T * ((n : Rat) * k * c) ≥ T * (k * d * c) :=
    Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt hT)
  calc T * (k * d * c) ≤ T * ((n : Rat) * k * c) := h2
    _ ≤ Q T n := h

/-- 一致性检查：零比特擦除零耗散 -/
theorem cost_zero (k T : Rat) : landauerCost k T 0 = 0 := by
  simp [landauerCost]

/-- 推演 4：耗散对 n 单调 -/
theorem cost_mono (k T : Rat) (hk : 0 < k) (hT : 0 < T) {m n : Nat} (hmn : m ≤ n) :
    landauerCost k T m ≤ landauerCost k T n := by
  unfold landauerCost
  have hcast : (m : Rat) ≤ (n : Rat) := by exact_mod_cast hmn
  have hkc : 0 < k * T * c := Rat.mul_pos (Rat.mul_pos hk hT) c_pos
  calc k * T * (m : Rat) * c = k * T * c * (m : Rat) := by
        rw [Rat.mul_assoc (k * T) (m : Rat) c, Rat.mul_comm (m : Rat) c,
          ← Rat.mul_assoc (k * T) c (m : Rat)]
    _ ≤ k * T * c * (n : Rat) :=
        Rat.mul_le_mul_of_nonneg_left hcast (Rat.le_of_lt hkc)
    _ = k * T * (n : Rat) * c := by
        rw [Rat.mul_assoc (k * T) c (n : Rat), Rat.mul_comm c (n : Rat),
          ← Rat.mul_assoc (k * T) (n : Rat) c]

end LandauerTaichi
