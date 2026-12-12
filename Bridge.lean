import Examples
import Layers
import Arithmetic

/-!
# From enumerated objects to the numerical interface

The general identities here make no assumptions about any W table.
The numerical results require explicit inputs for the remaining steps
in the specialized, accelerated 21-point computation.
-/
namespace T21.Bridge

open T21.General T21.Partition

private theorem append_one (xs : List Nat) (a : Nat) :
    (xs ++ [a]).sum = xs.sum + a := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, List.sum_cons, ih, Nat.add_assoc]

theorem as_range (f : Nat → Nat) (n : Nat) :
    Arithmetic.sumBelow f n = ((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Arithmetic.sumBelow, ih, List.range_succ, List.map_append,
      List.map_cons, List.map_nil, append_one]

/-- Off-diagonal part of the transform, expressed using the actual objects. -/
theorem split_last (n : Nat) :
    topologies n = posets n +
      Arithmetic.sumBelow (fun k => Transform.stirling n k * posets k) n := by
  rw [Transform.stirling_transform, List.range_succ, List.map_append,
    List.map_cons, List.map_nil, append_one, Transform.stirling_self, Nat.one_mul, as_range, Nat.add_comm]

theorem extra21
    (p : ∀ k, k < 21 → posets k = Arithmetic.prior k)
    (s : ∀ k, k < 21 → Transform.stirling 21 k = Arithmetic.stirling 21 k) :
    topologies 21 = posets 21 + Arithmetic.extra 21 := by
  rw [split_last 21]
  unfold Arithmetic.extra
  rw [as_range, as_range]
  congr 2
  apply List.map_congr_left
  intro k hk
  rw [s k (List.mem_range.mp hk), p k (List.mem_range.mp hk)]

/-- Remaining claims about actual finite objects. No premise supplies either
21-point total, the count of the empty layer or either summation formula. -/
structure RequiredInputs : Prop where
  prior : ∀ k, 4 ≤ k → k < 21 → posets k = Arithmetic.prior k
  partitions : ∀ k, 2 ≤ k → k < 21 → Transform.stirling 21 k = Arithmetic.stirling 21 k
  one : Layers.layer 21 1 = 21 * posets 20
  two : Layers.layer 21 2 = Arithmetic.binom 21 2 * posets 20
  three : 3 * Layers.layer 21 3 = 21 * Arithmetic.a2
  four : 4 * Layers.layer 21 4 = 21 * Arithmetic.a3
  five : 5 * Layers.layer 21 5 = 21 * Arithmetic.a4
  upper : ∀ k, 6 ≤ k → k ≤ 21 →
    Arithmetic.marked 21 (Layers.layer 21) k =
      Arithmetic.binom 21 k * Arithmetic.g21 (21-k)

theorem prior_of_inputs (h : RequiredInputs) (k : Nat) (hk : k < 21) :
    posets k = Arithmetic.prior k := by
  by_cases h4 : 4 ≤ k
  · exact h.prior k h4 hk
  have e : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases e with rfl | rfl | rfl | rfl
  · exact posets_zero
  · exact posets_one
  · exact posets_two
  · exact posets_three

theorem partitions_of_inputs (h : RequiredInputs) (k : Nat) (hk : k < 21) :
    Transform.stirling 21 k = Arithmetic.stirling 21 k := by
  by_cases h2 : 2 ≤ k
  · exact h.partitions k h2 hk
  have e : k = 0 ∨ k = 1 := by omega
  rcases e with rfl | rfl
  · rw [Examples.zero_blocks 20]; decide
  · rw [Examples.one_block 20]; decide

theorem equations_of_inputs (h : RequiredInputs) :
    Arithmetic.Equations21 (Layers.layer 21) (posets 21) (topologies 21) where
  empty := Layers.no_empty 20
  one := h.one.trans (congrArg (21 * ·) (prior_of_inputs h 20 (by decide)))
  two := h.two.trans (congrArg (Arithmetic.binom 21 2 * ·) (prior_of_inputs h 20 (by decide)))
  three := h.three
  four := h.four
  five := h.five
  upper := h.upper
  posets := by rw [Layers.sum_layers, as_range]
  topologies := extra21 (prior_of_inputs h) (partitions_of_inputs h)

/-- Conditional on RequiredInputs, now about cardinalities of actual
partial orders and topologies. This file does not construct RequiredInputs. -/
theorem actual_totals_of_inputs (h : RequiredInputs) :
    posets 21 = 11143399635303347169354066896516456893675924711 ∧
    topologies 21 = 11642965089261732001208612355365207830684090459 :=
  Arithmetic.totals21_of_equations (equations_of_inputs h)

end T21.Bridge
