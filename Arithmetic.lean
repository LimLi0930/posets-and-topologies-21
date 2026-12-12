import Init

/-!
# Arithmetic after the graph enumeration

The enumeration supplies three *antichain*
totals A₂, A₃ and A₄, after the divisions in wheel.md.
This file checks the calculation from those inputs to the stated integers.
It does not assume any 21-point poset or topology total in the definitions.

The lower-order inputs below are transcribed from inputs.json. The two
extra entries at m = 16 and 17 of its 20-point moment array are deliberately
excluded. The antichain totals are the A lines of result.txt. These are
numerical inputs, not assertions about the cardinality of a type in Lean.
-/

namespace T21.Arithmetic

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-! ## Numeric inputs -/

/-- P(m), for 0 ≤ m ≤ 20. Other indices are not used. -/
def prior : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 3
  | 3 => 19
  | 4 => 219
  | 5 => 4231
  | 6 => 130023
  | 7 => 6129859
  | 8 => 431723379
  | 9 => 44511042511
  | 10 => 6611065248783
  | 11 => 1396281677105899
  | 12 => 414864951055853499
  | 13 => 171850728381587059351
  | 14 => 98484324257128207032183
  | 15 => 77567171020440688353049939
  | 16 => 83480529785490157813844256579
  | 17 => 122152541250295322862941281269151
  | 18 => 241939392597201176602897820148085023
  | 19 => 646099441937791106493755218560442089979
  | 20 => 2318349898859360533546006682188851320190219
  | _ => 0

/-- G(m,20-m) for 0 ≤ m ≤ 14. -/
def g20 : Nat → Nat
  | 0 => 1
  | 1 => 524288
  | 2 => 69494317714
  | 3 => 2358040486287518
  | 4 => 20957826183425938786
  | 5 => 50889684102725433736358
  | 6 => 36439420543224580922521234
  | 7 => 8770406046998955617108147558
  | 8 => 860290809866387706941253691666
  | 9 => 42719140637254232853453869292998
  | 10 => 1286302082334271237221971618386354
  | 11 => 26594201923615043575367043080024198
  | 12 => 409710794499865245448522252669743346
  | 13 => 4969318302831292386496143274566134438
  | 14 => 49311354272058885133715081077027041874
  | _ => 0

/-- G(m,21-m) for 0 ≤ m ≤ 15. -/
def g21 : Nat → Nat
  | 0 => 1
  | 1 => 1048576
  | 2 => 277202429878
  | 3 => 18647058749946646
  | 4 => 324626058203330487718
  | 5 => 1508457864340874746062766
  | 6 => 1979766486751829839307362678
  | 7 => 812019992157967369747867970686
  | 8 => 122711253520378705207372778007958
  | 9 => 8476725026550772573854038745680686
  | 10 => 329194505478756941370351625683054358
  | 11 => 8366619167496058264753676227806474046
  | 12 => 153796544941396583358551013338771523958
  | 13 => 2183735616392150828084926641536639387566
  | 14 => 25045916401971385612995761400178581835318
  | 15 => 239513426791767278396980156413584136832126
  | _ => 0

def a2 : Nat := 250494630540726799702649301222535459184154930
def a3 : Nat := 591862112264293963170946511772454776308112300
def a4 : Nat := 733396727132391579338815224113880263484207855

def b2 : Nat := 62335055639097559169000823061153104969897
def b3 : Nat := 136808268361587318436248833672847908584263
def b4 : Nat := 155299587775929455642428949938913789382684

/-! ## Computation over natural numbers -/

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

def binom (n k : Nat) : Nat :=
  if k ≤ n then factorial n / (factorial k * factorial (n-k)) else 0

/-- Sum of f(i) over 0 ≤ i < n. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumBelow f n + f n

/-- Separate the positive and negative terms before any subtraction. -/
def part (g : Nat → Nat) (m parity : Nat) : Nat :=
  sumBelow (fun i => if i % 2 = parity then binom m i * g (m-i) else 0) (m+1)

def invert (g : Nat → Nat) (m : Nat) : Nat := part g m 0 - part g m 1

/-- Count layers via antichains for 1 ≤ j ≤ 5 and by moment inversion above. -/
def layer (n : Nat) (g : Nat → Nat) (x y z : Nat) : Nat → Nat
  | 0 => 0
  | 1 => n * prior (n-1)
  | 2 => binom n 2 * prior (n-1)
  | 3 => n * x / 3
  | 4 => n * y / 4
  | 5 => n * z / 5
  | j+6 => binom n (j+6) * invert g (n-(j+6))

/-- Count surjections by inclusion-exclusion and forget the k labels. -/
def stirling (n k : Nat) : Nat := invert (fun t => t^n) k / factorial k

/-- All terms below the diagonal of the Stirling transform. -/
def extra (n : Nat) : Nat :=
  sumBelow (fun k => stirling n k * prior k) n

def layers21 (x y z : Nat) := layer 21 g21 x y z
def layers20 := layer 20 g20 b2 b3 b4
def posets21 (x y z : Nat) : Nat := sumBelow (layers21 x y z) 22
def topologies21 (x y z : Nat) : Nat := posets21 x y z + extra 21

/-- The k-th binomial moment of a table of layers l. -/
def marked (n : Nat) (l : Nat → Nat) (k : Nat) : Nat :=
  sumBelow (fun i => binom (k+i) k * l (k+i)) (n+1-k)

/-! ## Finite checks with explicit scope -/

private def allBelow (test : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => allBelow test n && test n

private theorem fromAll {test : Nat → Bool} {n j : Nat}
    (h : allBelow test n = true) (hj : j < n) : test j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases e : j = n
    · exact e.symm ▸ h.2
    · exact ih h.1 (by omega)

/-- Positive and negative subtotals, the quotient, and the forward moment agree exactly. -/
def LayerOK (n : Nat) (g l : Nat → Nat) (m : Nat) : Prop :=
  part g m 1 + invert g m = part g m 0 ∧
  l (n-m) = binom n (n-m) * invert g m ∧
  marked n l (n-m) = binom n (n-m) * g m

instance (n : Nat) (g l : Nat → Nat) (m : Nat) : Decidable (LayerOK n g l m) := by
  unfold LayerOK
  infer_instance

theorem largeLayers21 (m : Nat) (hm : m ≤ 15) :
    LayerOK 21 g21 (layers21 a2 a3 a4) m := by
  have cert : allBelow (fun i => decide (LayerOK 21 g21 (layers21 a2 a3 a4) i)) 16 = true :=
    by decide
  exact of_decide_eq_true (fromAll cert (j := m) (by omega))

theorem largeLayers20 (m : Nat) (hm : m ≤ 14) : LayerOK 20 g20 layers20 m := by
  have cert : allBelow (fun i => decide (LayerOK 20 g20 layers20 i)) 15 = true :=
    by decide
  exact of_decide_eq_true (fromAll cert (j := m) (by omega))

theorem smallDivisions :
    3 * layers21 a2 a3 a4 3 = 21 * a2 ∧
    4 * layers21 a2 a3 a4 4 = 21 * a3 ∧
    5 * layers21 a2 a3 a4 5 = 21 * a4 ∧
    3 * layers20 3 = 20 * b2 ∧
    4 * layers20 4 = 20 * b3 ∧
    5 * layers20 5 = 20 * b4 := by decide

def ExactStirling (n k : Nat) : Prop :=
  part (fun t => t^n) k 1 + factorial k * stirling n k =
    part (fun t => t^n) k 0

instance (n k : Nat) : Decidable (ExactStirling n k) := by
  unfold ExactStirling
  infer_instance

theorem stirlingExact (k : Nat) (hk : k ≤ 21) :
    ExactStirling 20 k ∧ ExactStirling 21 k := by
  have cert : allBelow (fun j => decide (ExactStirling 20 j ∧ ExactStirling 21 j)) 22 = true :=
    by decide
  exact of_decide_eq_true (fromAll cert (j := k) (by omega))

theorem smallerCase :
    sumBelow layers20 21 = prior 20 ∧
    sumBelow layers20 21 + extra 20 = 2444993644239788020763559347254270305422234 ∧
    marked 20 layers20 3 = binom 20 3 * 18539029019606797121385291203257246065878 := by
  decide

theorem recoveredMoments21 :
    marked 21 (layers21 a2 a3 a4) 5 =
      binom 21 5 * 1955063573960991602774711339914357325810518 ∧
    marked 21 (layers21 a2 a3 a4) 4 =
      binom 21 4 * 13869711205624124402259626238283707467345806 ∧
    marked 21 (layers21 a2 a3 a4) 3 =
      binom 21 3 * 86758348640320059303808756290767274534174358 := by
  decide

theorem nonT0_21 :
    extra 21 = 499565453958384831854545458848750937008165748 := by decide

/-- Conditional on the numerical input data specified at the top of this file. -/
theorem totals21 :
    posets21 a2 a3 a4 = 11143399635303347169354066896516456893675924711 ∧
    topologies21 a2 a3 a4 = 11642965089261732001208612355365207830684090459 := by
  decide

/-- The inputs can be replaced by any expressions giving the same three sums. -/
theorem totals21_of_sums {x y z : Nat} (hx : x = a2) (hy : y = a3) (hz : z = a4) :
    posets21 x y z = 11143399635303347169354066896516456893675924711 ∧
    topologies21 x y z = 11642965089261732001208612355365207830684090459 := by
  rw [hx, hy, hz]
  exact totals21

theorem residue21 :
    topologies21 a2 a3 a4 % 8781255685762560000 = 7916627188582330459 := by
  rw [totals21.2]

/-! ## Uniqueness of the numerical solution

The input equations below use the forward moment transform, not its
inverse. The uniqueness result therefore applies to *any* table of layers
obeying the displayed equations, regardless of how it was constructed.
-/

private theorem diagonal (j : Nat) : binom j j = 1 := by
  have pos : 0 < factorial j := by
    induction j with
    | zero => decide
    | succ j ih => exact Nat.mul_pos (Nat.succ_pos j) ih
  simp [binom, factorial, Nat.div_self pos]

private theorem cancelTail {f g : Nat → Nat} {m : Nat}
    (hs : sumBelow f (m+1) = sumBelow g (m+1))
    (ht : ∀ i, 0 < i → i ≤ m → f i = g i) : f 0 = g 0 := by
  induction m with
  | zero => simpa [sumBelow] using hs
  | succ m ih =>
    simp only [sumBelow] at hs
    rw [ht (m+1) (by omega) (by omega)] at hs
    exact ih (Nat.add_right_cancel hs) (fun i h hi => ht i h (by omega))

/-- Agreement of the moments from k = lo up determines all those layers. -/
theorem marked_injective {n lo : Nat} {l r : Nat → Nat}
    (h : ∀ k, lo ≤ k → k ≤ n → marked n l k = marked n r k)
    {j : Nat} (hj : lo ≤ j) (hn : j ≤ n) : l j = r j := by
  suffices aux : ∀ m k, lo ≤ k → k ≤ n → n-k < m → l k = r k from
    aux (n+1) j hj hn (by omega)
  intro m
  induction m with
  | zero => intro k _ _ hm; omega
  | succ m ih =>
    intro k hlo hhi hm
    have he := h k hlo hhi
    unfold marked at he
    rw [show n+1-k = n-k+1 by omega] at he
    have h0 := cancelTail he (by
      intro i hi hi'
      have eq := ih (k+i) (by omega) (by omega) (by omega)
      exact congrArg (fun a => binom (k+i) k * a) eq)
    simpa [diagonal] using h0

/-- All unknowns (l, p, t) are constrained only by the layer and total equations. -/
structure Equations21 (l : Nat → Nat) (p t : Nat) : Prop where
  empty : l 0 = 0
  one : l 1 = 21 * prior 20
  two : l 2 = binom 21 2 * prior 20
  three : 3 * l 3 = 21 * a2
  four : 4 * l 4 = 21 * a3
  five : 5 * l 5 = 21 * a4
  upper : ∀ k, 6 ≤ k → k ≤ 21 → marked 21 l k = binom 21 k * g21 (21-k)
  posets : p = sumBelow l 22
  topologies : t = p + extra 21

theorem solution21 :
    Equations21 (layers21 a2 a3 a4) (posets21 a2 a3 a4) (topologies21 a2 a3 a4) := by
  refine ⟨rfl, rfl, rfl, smallDivisions.1, smallDivisions.2.1,
    smallDivisions.2.2.1, ?_, rfl, rfl⟩
  intro k hlo hhi
  have eq := (largeLayers21 (21-k) (by omega)).2.2
  rw [show 21-(21-k) = k by omega] at eq
  exact eq

theorem layer_unique21 {l : Nat → Nat} {p t : Nat} (h : Equations21 l p t)
    {j : Nat} (hj : j ≤ 21) : l j = layers21 a2 a3 a4 j := by
  by_cases high : 6 ≤ j
  · apply marked_injective (n := 21) _ high hj
    intro k lo hi
    exact (h.upper k lo hi).trans (solution21.upper k lo hi).symm
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.empty.trans solution21.empty.symm
  · exact h.one.trans solution21.one.symm
  · exact h.two.trans solution21.two.symm
  · have eq := h.three.trans solution21.three.symm
    omega
  · have eq := h.four.trans solution21.four.symm
    omega
  · have eq := h.five.trans solution21.five.symm
    omega

private theorem sumBelow_congr {f g : Nat → Nat} {n : Nat}
    (h : ∀ j, j < n → f j = g j) : sumBelow f n = sumBelow g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumBelow]
    rw [ih (fun j hj => h j (by omega)), h n (by omega)]

/-- The layer equations and input numbers force both reported totals. -/
theorem totals21_of_equations {l : Nat → Nat} {p t : Nat} (h : Equations21 l p t) :
    p = 11143399635303347169354066896516456893675924711 ∧
    t = 11642965089261732001208612355365207830684090459 := by
  have hp : p = posets21 a2 a3 a4 :=
    h.posets.trans (sumBelow_congr (fun j hj => layer_unique21 h (by omega)))
  have ht : t = topologies21 a2 a3 a4 :=
    h.topologies.trans (congrArg (fun x => x + extra 21) hp)
  exact ⟨hp.trans totals21.1, ht.trans totals21.2⟩

end T21.Arithmetic
