import Cited

/-!
# 低阶拓扑数与低阶偏序数的等价替换

在仓库根目录运行 `lake build` 和 `lake env lean Audit.lean`。

`past_iff` 证明两种低阶输入等价。0 至 8 点的偏序数已由仓库证明。
`difference21` 表明仅给定低阶拓扑数时，斯特林变换可以确定 21 点的差额。
`equivalent` 和 `totals` 明列当前分层算法推导两个十进制总数还需要的条件。
-/
namespace T21.StirlingInputs

open T21.General T21.Partition T21.Pivot T21.GroupSizes T21.WheelSum

/-- 仅使用 9 至 20 点的候选拓扑数。表中数值由偏序表经斯特林变换计算，
与实际基数相等这件事单独列为 PastT 假设。 -/
def table : Nat → Nat
  | 9 => 63260289423
  | 10 => 8977053873043
  | 11 => 1816846038736192
  | 12 => 519355571065774021
  | 13 => 207881393656668953041
  | 14 => 115617051977054267807460
  | 15 => 88736269118586244492485121
  | 16 => 93411113411710039565210494095
  | 17 => 134137950093337880672321868725846
  | 18 => 261492535743634374805066126901117203
  | 19 => 689054943207246404281592791142107048261
  | 20 => 2444993644239788020763559347254270305422234
  | _ => 0

def PastT : Prop := ∀ n, 9 ≤ n → n ≤ 20 → topologies n = table n

def PastP : Prop := ∀ n, 9 ≤ n → n ≤ 20 → posets n = Arithmetic.prior n

/- decide 只负责检查两个有限整数表之间的运算。 -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem numeric : ∀ i : Fin 12, table (i.val+9) =
    Arithmetic.prior (i.val+9) + Arithmetic.extra (i.val+9) := by decide

/-- 一旦知道较小阶的偏序数，对角线系数为 1，故可消去相同的低阶贡献。 -/
theorem step (n : Nat) (lo : 9 ≤ n) (hi : n ≤ 20)
    (h : ∀ k, k < n → posets k = Arithmetic.prior k) :
    topologies n = table n ↔ posets n = Arithmetic.prior n := by
  have tab : table n = Arithmetic.prior n + Arithmetic.extra n := by
    have t := numeric ⟨n-9, by omega⟩
    dsimp only at t
    rwa [Nat.sub_add_cancel lo] at t
  have low : Arithmetic.sumBelow (fun k => Transform.stirling n k * posets k) n =
      Arithmetic.extra n := by
    unfold Arithmetic.extra
    rw [Bridge.as_range, Bridge.as_range]
    congr 1
    apply List.map_congr_left
    intro k hk
    have lt := List.mem_range.mp hk
    rw [Transform.stirling_checked n k (by omega) (by omega), h k lt]
  rw [Bridge.split_last, low, tab]
  exact ⟨Nat.add_right_cancel, fun e => congrArg (· + Arithmetic.extra n) e⟩

theorem recover (ht : PastT) (n : Nat) (hn : n ≤ 20) :
    posets n = Arithmetic.prior n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases lo : 9 ≤ n
    · exact (step n lo hn (fun k lt => ih k lt (by omega))).mp (ht n lo hn)
    · exact Executable.small_posets n (by omega)

theorem past_iff : PastT ↔ PastP := by
  constructor
  · exact fun ht n _ hi => recover ht n hi
  · intro hp n lo hi
    apply (step n lo hi ?_).mpr (hp n lo hi)
    intro k lt
    by_cases h : 9 ≤ k
    · exact hp k h (by omega)
    · exact Executable.small_posets k (by omega)

theorem difference21 (ht : PastT) :
    topologies 21 = posets 21 + 499565453958384831854545458848750937008165748 := by
  rw [Bridge.extra21 (fun k hk => recover ht k (by omega)), Arithmetic.nonT0_21]

/-- 只引用低阶拓扑数时，两个 21 点目标等价。这里没有假设任一目标成立。 -/
theorem targets_iff (ht : PastT) :
    topologies 21 = 11642965089261732001208612355365207830684090459 ↔
    posets 21 = 11143399635303347169354066896516456893675924711 := by
  rw [difference21 ht]
  omega

/-- 仅替换低阶总数。两个方向都成立，无需同时假定 PastT 和 PastP。 -/
theorem equivalent (ms : Enumeration (Tuple 18)) (ts : Enumeration (Tuple 16)) :
    Bridge.RequiredInputs ↔ PastT ∧
      (∀ m, 6 ≤ m → m ≤ 15 → Marked.moment m (21-m) = Arithmetic.g21 m) ∧
      Cited.WheelChecks ms ts := by
  rw [Cited.equivalent ms ts, past_iff]
  constructor
  · rintro ⟨known, w⟩
    exact ⟨known.prior, known.ideals, w⟩
  · rintro ⟨p, g, w⟩
    exact ⟨⟨p, g⟩, w⟩

/-- 当前轮图路线仍需另外十个下闭集矩和三个轮图加权和。 -/
theorem totals {ms : Enumeration (Tuple 18)} {ts : Enumeration (Tuple 16)}
    (ht : PastT)
    (g : ∀ m, 6 ≤ m → m ≤ 15 → Marked.moment m (21-m) = Arithmetic.g21 m)
    (w : Cited.WheelChecks ms ts) :
    posets 21 = 11143399635303347169354066896516456893675924711 ∧
    topologies 21 = 11642965089261732001208612355365207830684090459 :=
  Bridge.actual_totals_of_inputs ((equivalent ms ts).mpr ⟨ht, g, w⟩)

end T21.StirlingInputs
