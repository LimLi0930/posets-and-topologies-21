import Bridge

/-!
# Replacing all three antichain counts by independent ideal moments

The values for the last three moments can be tested without using any
antichain or wheel data. The moment index is the number of residual labels.
The equivalence below is about the input obligations, not the two totals alone.
-/
namespace T21.Crosscheck

open T21.Arithmetic T21.Bridge T21.Layers T21.Marked

def reference : Nat → Nat
  | 16 => 1955063573960991602774711339914357325810518
  | 17 => 13869711205624124402259626238283707467345806
  | 18 => 86758348640320059303808756290767274534174358
  | m => g21 m

theorem reference_small (m : Nat) (h : m ≤ 15) : reference m = g21 m := by
  unfold reference
  split <;> first | omega | rfl

theorem target (k : Nat) (lo : 3 ≤ k) (hi : k ≤ 21) :
    marked 21 (layers21 a2 a3 a4) k = binom 21 k * reference (21-k) := by
  by_cases large : 6 ≤ k
  · rw [reference_small _ (by omega)]
    exact solution21.upper k large hi
  have e : k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases e with rfl | rfl | rfl
  · exact recoveredMoments21.2.2
  · exact recoveredMoments21.2.1
  · exact recoveredMoments21.1

theorem layers_from_moments
    (g : ∀ m, m ≤ 18 → moment m (21-m) = reference m)
    (j : Nat) (lo : 3 ≤ j) (hi : j ≤ 21) :
    layer 21 j = layers21 a2 a3 a4 j := by
  apply marked_injective (n := 21) _ lo hi
  intro k low high
  have h := g (21-k) (by omega)
  rw [show 21-(21-k) = k by omega] at h
  rw [marked_moment 21 k high, h, target k low high]

/-- This criterion consists entirely of equalities of terminating programs.
Evaluating it by exhaustive enumeration is costly. -/
structure Computations : Prop where
  orders : ∀ k, 9 ≤ k → k < 21 → VerifiedCounts.compute k = prior k
  ideals : ∀ m, 6 ≤ m → m ≤ 18 → MomentFast.compute m (21-m) = reference m

theorem inputs (h : Computations) : RequiredInputs := by
  have g : ∀ m, m ≤ 18 → moment m (21-m) = reference m := by
    intro m hm
    by_cases small : m ≤ 5
    · rw [reference_small m (by omega)]
      exact MomentFive.small m small
    rw [MomentFast.compute_eq, h.ideals m (by omega) hm]
  have l := layers_from_moments g
  refine ⟨fun k lo hi => (VerifiedCounts.compute_correct k).trans (h.orders k lo hi),
    ?_, ?_, ?_, ?_⟩
  · have e := Antichains.three.symm.trans
      ((congrArg (3 * ·) (l 3 (by decide) (by decide))).trans solution21.three)
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 21) e
  · have e := Antichains.four.symm.trans
      ((congrArg (4 * ·) (l 4 (by decide) (by decide))).trans solution21.four)
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 21) e
  · have e := Antichains.five.symm.trans
      ((congrArg (5 * ·) (l 5 (by decide) (by decide))).trans solution21.five)
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 21) e
  · intro k lo hi
    have e := g (21-k) (by omega)
    rwa [show 21-(21-k) = k by omega, reference_small _ (by omega)] at e

private theorem binom_pos (n k : Nat) (h : k ≤ n) : 0 < binom n k := by
  rw [← choose_eq_binom]
  have a := factorial_pos n
  rw [← choose_factor n k h] at a
  exact Nat.pos_of_ne_zero (by intro e; rw [e, Nat.zero_mul] at a; omega)

theorem computations (h : RequiredInputs) : Computations where
  orders k lo hi := (VerifiedCounts.compute_correct k).symm.trans (h.prior k lo hi)
  ideals m _ hi := by
    let k := 21 - m
    have low : 3 ≤ k := by omega
    have high : k ≤ 21 := by omega
    have em : marked 21 (layer 21) k = marked 21 (layers21 a2 a3 a4) k := by
      unfold marked
      rw [Bridge.as_range, Bridge.as_range]
      congr 1
      apply List.map_congr_left
      intro i hi'
      have := List.mem_range.mp hi'
      rw [layer_unique21 (equations_of_inputs h) (j := k+i) (by omega)]
    rw [marked_moment 21 k high, target k low high] at em
    have eq := Nat.eq_of_mul_eq_mul_left (binom_pos _ _ high) em
    rw [show 21-k = m by omega, MomentFast.compute_eq] at eq
    exact eq

theorem equivalent : Computations ↔ RequiredInputs := ⟨inputs, computations⟩

theorem actual_totals_of_computations (h : Computations) :
    General.posets 21 = 11143399635303347169354066896516456893675924711 ∧
    Partition.topologies 21 = 11642965089261732001208612355365207830684090459 :=
  actual_totals_of_inputs (inputs h)

end T21.Crosscheck
