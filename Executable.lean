import StirlingProof
import Five
import Six
import Seven
import Eight

/-!
# An executable recurrence for labeled finite topologies

The program uses only the input size. The proof connects its value to
cardinality as defined from the open-set axioms, at every natural number.
This direct evaluation has no compression and is for small instances.
-/
namespace T21.Executable

open T21.Partition T21.General

def coeff : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 0
  | n+1, k+1 => coeff n k + (k+1) * coeff n (k+1)

theorem coeff_correct (n k : Nat) : Transform.stirling n k = coeff n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact Transform.stirling_self 0
    | succ k => exact Transform.stirling_above (Nat.succ_pos _)
  | succ n ih =>
    cases k with
    | zero => exact Examples.zero_blocks n
    | succ k => rw [Transform.stirling_succ, ih, ih, coeff]

def compute (n : Nat) : Nat :=
  ((List.range (n+1)).map (fun k => coeff n k * VerifiedCounts.compute k)).sum

theorem correct (n : Nat) : topologies n = compute n := by
  rw [Transform.stirling_transform, compute]
  congr 1
  apply List.map_congr_left
  intro k _
  rw [coeff_correct, VerifiedCounts.compute_correct]

/-- The entries through eight of the previously supplied table are theorems. -/
theorem small_posets (k : Nat) (hk : k ≤ 8) : posets k = Arithmetic.prior k := by
  have e : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact posets_zero
  · exact posets_one
  · exact posets_two
  · exact posets_three
  · exact posets_four
  · exact posets_five
  · exact posets_six
  · exact posets_seven
  · exact posets_eight

/-- Reuse the proven equalities, so the kernel need not expand the same
deletion tree a second time. -/
theorem small_transform (n : Nat) (h : n ≤ 8) :
    topologies n = ((List.range (n+1)).map (fun k => coeff n k * Arithmetic.prior k)).sum := by
  rw [Transform.stirling_transform]
  congr 1
  apply List.map_congr_left
  intro k hk
  have := List.mem_range.mp hk
  rw [coeff_correct, small_posets k (by omega)]

theorem four : topologies 4 = 355 := by rw [small_transform 4 (by decide)]; decide
theorem five : topologies 5 = 6942 := by rw [small_transform 5 (by decide)]; decide
theorem six : topologies 6 = 209527 := by rw [small_transform 6 (by decide)]; decide

theorem seven : topologies 7 = 9535241 := by rw [small_transform 7 (by decide)]; decide

theorem eight : topologies 8 = 642779354 := by rw [small_transform 8 (by decide)]; decide

end T21.Executable
