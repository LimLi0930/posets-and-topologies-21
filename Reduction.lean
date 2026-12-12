import WheelFour
import HighLayers
import Executable

/-!
# A second verified algorithm using the accelerated decomposition

At size n+1 the two lowest nonzero layers reuse P(n). The next three
sum wheel counts on n-2 vertices, and larger layers use ideal moments
on at most n-5 vertices. No table or external counts occur in the program.
The straightforward loops over colorings and orders are very expensive.
-/
namespace T21.Reduction

open T21.General T21.Partition
open T21.Arithmetic (binom)
open T21.Layers T21.FirstLayers

def term (n prev : Nat) : Nat → Nat
  | 0 => 0
  | 1 => n * prev
  | 2 => binom n 2 * prev
  | 3 => n * Wheels.run (n-3) / 3
  | 4 => n * WheelTriples.run (n-4) / 4
  | 5 => n * WheelFour.run (n-5) / 5
  | k+6 => HighLayers.run n (k+6)

theorem third (m : Nat) : 3 * layer (m+3) 3 = (m+3) * Wheels.run m :=
  (Antichains.layer_antichains m 2).trans (congrArg ((m+3) * ·) (Wheels.correct m))

theorem fourth (m : Nat) : 4 * layer (m+4) 4 = (m+4) * WheelTriples.run m :=
  (Antichains.layer_antichains m 3).trans (congrArg ((m+4) * ·) (WheelTriples.correct m))

theorem fifth (m : Nat) : 5 * layer (m+5) 5 = (m+5) * WheelFour.run m :=
  (Antichains.layer_antichains m 4).trans (congrArg ((m+5) * ·) (WheelFour.correct m))

theorem by_layer (n k : Nat) (h : k ≤ n+1) :
    layer (n+1) k = term (n+1) (posets n) k := by
  match k with
  | 0 => exact no_empty n
  | 1 => exact layer_one n
  | 2 =>
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    rw [term, layer_two m, Marked.choose_eq_binom]
  | 3 =>
    obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
    rw [term, show m+2+1-3 = m by omega, ← third m]
    exact (Nat.mul_div_cancel_left _ (by decide)).symm
  | 4 =>
    obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
    rw [term, show m+3+1-4 = m by omega, ← fourth m]
    exact (Nat.mul_div_cancel_left _ (by decide)).symm
  | 5 =>
    obtain ⟨m,rfl⟩ : ∃ m, n = m+4 := ⟨n-4, by omega⟩
    rw [term, show m+4+1-5 = m by omega, ← fifth m]
    exact (Nat.mul_div_cancel_left _ (by decide)).symm
  | i+6 => exact HighLayers.correct _ _ h

def orders : Nat → Nat
  | 0 => 1
  | n+1 => ((List.range (n+2)).map (term (n+1) (orders n))).sum

theorem orders_correct (n : Nat) : posets n = orders n := by
  induction n with
  | zero => exact posets_zero
  | succ n ih =>
    rw [sum_layers, orders, ← ih]
    congr 1
    apply List.map_congr_left
    intro k hk
    have := List.mem_range.mp hk
    exact by_layer n k (by omega)

def compute (n : Nat) : Nat :=
  ((List.range (n+1)).map (fun k => Executable.coeff n k * orders k)).sum

theorem correct (n : Nat) : topologies n = compute n := by
  rw [Transform.stirling_transform, compute]
  congr 1
  apply List.map_congr_left
  intro k _
  rw [Executable.coeff_correct, orders_correct]

theorem independent (n : Nat) : compute n = Executable.compute n :=
  (correct n).symm.trans (Executable.correct n)

theorem twenty_one : posets 21 = orders 21 ∧ topologies 21 = compute 21 :=
  ⟨orders_correct 21, correct 21⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem small : compute 5 = 6942 := by decide +kernel

end T21.Reduction
