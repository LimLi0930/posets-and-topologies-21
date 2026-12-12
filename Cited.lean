import Bridge
import TupleSums

/-!
# The 21-point result with its two sources of numerical evidence

The lower-order data are cited in SOURCES.md. The three additional sums
use the mathematical counts of individual wheels. None of the numerical
hypotheses below follows merely from parsing a file. No hypothesis contains
either of the claimed 21-point totals.
-/
namespace T21.Cited

open T21.Pivot T21.GroupSizes T21.WheelSum

/-- Twelve poset counts and ten ideal moments reconstructed by verify.py
from the cited lower-order data. The parameter records the mathematical
interpretation of these numbers, not a run of the Python script. -/
structure LowerCounts : Prop where
  prior : ∀ n, 9 ≤ n → n ≤ 20 → General.posets n = Arithmetic.prior n
  ideals : ∀ m, 6 ≤ m → m ≤ 15 → Marked.moment m (21-m) = Arithmetic.g21 m

/-- The contribution of the wheel computation to this project. The first
two sums group colorings of all 18 labels by multiplicity. The last fixes two colors
first, then groups the other 16 labels. Each wheel still has 18 vertices. -/
structure WheelChecks (ms : Enumeration (Tuple 18)) (ts : Enumeration (Tuple 16)) : Prop where
  pairs : Arithmetic.binom 20 2 *
    (ms.items.map (fun m => weight m * Wcount m.val)).sum = Arithmetic.a2
  triples : 20 * 19 * TupleSums.centers ms = 6 * Arithmetic.a3
  quadruples : Arithmetic.binom 20 4 * ((TupleSums.doubled ts).toNat / 2) = Arithmetic.a4

variable {ms : Enumeration (Tuple 18)} {ts : Enumeration (Tuple 16)}

theorem inputs (known : LowerCounts) (w : WheelChecks ms ts) : Bridge.RequiredInputs where
  prior n lo hi := known.prior n lo (by omega)
  three := (pairs_by_size ms).trans w.pairs
  four := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
    ((TupleSums.triples (n := 17) ms).trans w.triples)
  five := (TupleSums.quadruples ts).trans w.quadruples
  upper k lo hi := by
    have h := known.ideals (21-k) (by omega) (by omega)
    rwa [show 21-(21-k) = k by omega] at h

/-- This split is equivalent to the original obligations for every valid
enumeration of the tuples. Existence is provided by WheelSum.profiles. -/
theorem equivalent (ms : Enumeration (Tuple 18)) (ts : Enumeration (Tuple 16)) :
    Bridge.RequiredInputs ↔ LowerCounts ∧ WheelChecks ms ts := by
  constructor
  · intro h
    refine ⟨⟨fun n lo hi => h.prior n lo (by omega), ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · intro m lo hi
      have v := h.upper (21-m) (by omega) (by omega)
      rwa [show 21-(21-m) = m by omega] at v
    · exact (pairs_by_size ms).symm.trans h.three
    · exact (TupleSums.triples (n := 17) ms).symm.trans (congrArg (6 * ·) h.four)
    · exact (TupleSums.quadruples ts).symm.trans h.five
  · exact fun h => inputs h.1 h.2

theorem totals (known : LowerCounts) (w : WheelChecks ms ts) :
    General.posets 21 = 11143399635303347169354066896516456893675924711 ∧
    Partition.topologies 21 = 11642965089261732001208612355365207830684090459 :=
  Bridge.actual_totals_of_inputs (inputs known w)

end T21.Cited
