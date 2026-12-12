import Executable
import MomentFive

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
    (p : ∀ k, k < 21 → posets k = Arithmetic.prior k) :
    topologies 21 = posets 21 + Arithmetic.extra 21 := by
  rw [split_last 21]
  unfold Arithmetic.extra
  rw [as_range, as_range]
  congr 2
  apply List.map_congr_left
  intro k hk
  have lt := List.mem_range.mp hk
  rw [Transform.stirling21 k (Nat.le_of_lt lt), p k lt]

/-- Remaining claims about actual finite objects. No premise supplies either
21-point total, the count of the empty layer or either summation formula. -/
structure RequiredInputs : Prop where
  prior : ∀ k, 9 ≤ k → k < 21 → posets k = Arithmetic.prior k
  three : Antichains.total 20 2 = Arithmetic.a2
  four : Antichains.total 20 3 = Arithmetic.a3
  five : Antichains.total 20 4 = Arithmetic.a4
  upper : ∀ k, 6 ≤ k → k < 16 →
    Marked.moment (21-k) k = Arithmetic.g21 (21-k)

theorem prior_of_inputs (h : RequiredInputs) (k : Nat) (hk : k < 21) :
    posets k = Arithmetic.prior k := by
  by_cases h9 : 9 ≤ k
  · exact h.prior k h9 hk
  · exact Executable.small_posets k (by omega)

theorem upper_of_inputs (h : RequiredInputs) (k : Nat) (lo : 6 ≤ k) (hi : k ≤ 21) :
    Marked.moment (21-k) k = Arithmetic.g21 (21-k) := by
  by_cases h16 : 16 ≤ k
  · exact MomentFive.upper k h16 hi
  · exact h.upper k lo (by omega)

theorem equations_of_inputs (h : RequiredInputs) :
    Arithmetic.Equations21 (Layers.layer 21) (posets 21) (topologies 21) where
  empty := Layers.no_empty 20
  one := FirstLayers.one.trans (congrArg (21 * ·) (prior_of_inputs h 20 (by decide)))
  two := FirstLayers.two.trans (congrArg (Arithmetic.binom 21 2 * ·) (prior_of_inputs h 20 (by decide)))
  three := Antichains.three.trans (congrArg (21 * ·) h.three)
  four := Antichains.four.trans (congrArg (21 * ·) h.four)
  five := Antichains.five.trans (congrArg (21 * ·) h.five)
  upper k lo hi := (Marked.marked_moment 21 k hi).trans
    (congrArg (Arithmetic.binom 21 k * ·) (upper_of_inputs h k lo hi))
  posets := by rw [Layers.sum_layers, as_range]
  topologies := extra21 (prior_of_inputs h)

/-- Conditional on RequiredInputs, now about cardinalities of actual
partial orders and topologies. This file does not construct RequiredInputs. -/
theorem actual_totals_of_inputs (h : RequiredInputs) :
    posets 21 = 11143399635303347169354066896516456893675924711 ∧
    topologies 21 = 11642965089261732001208612355365207830684090459 :=
  Arithmetic.totals21_of_equations (equations_of_inputs h)

end T21.Bridge
