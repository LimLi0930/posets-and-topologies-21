import Disjoint
import Executable
import WheelTriples
import SymReplay

/-!
# Certificates for individual wheel counts

The named rows below are literal claims about the mathematical wheel for
the indicated sizes. The row number is one-based. The proofs do not read
a TSV or take a claimed graph value on trust.
-/
namespace T21.Rows

open T21.GroupSizes T21.Disjoint T21.Pivot T21.Rotation
open T21.VerifiedCounts T21.Colors

theorem by_certificate {m v : Nat} (c : Labels m → Color)
    (rs : List SymReplay.Ref) (xs : List SymReplay.Node)
    (h : SymReplay.check (⟨m, Wheels.graphOf c, v, rs⟩ :: xs) = true) :
    Wcount (sizes (WheelTriples.points m) c) = v := by
  have ok : Symmetry.Admissible (Wheels.graphOf c) :=
    ⟨wheelInterval c, (wheel_optional c).trans (Wheels.graph_correct c)⟩
  rw [← count_of_sizes, Wheels.value]
  exact SymReplay.check_sound _ h _ List.mem_cons_self ok

theorem product (a b c : Nat) (ha : a ≤ 8) (hb : b ≤ 8) (hc : c ≤ 8) :
    Wcount (odd a b c) = Arithmetic.prior a * Arithmetic.prior b * Arithmetic.prior c := by
  rw [odd_count, Executable.small_posets a ha, Executable.small_posets b hb,
    Executable.small_posets c hc]

theorem w21_1417 : Wcount (odd 2 8 8) = 559155227925532923 := by
  rw [product 2 8 8 (by decide) (by decide) (by decide)]
  decide

theorem w21_1892 : Wcount (odd 3 7 8) = 50281665365197659 := by
  rw [product 3 7 8 (by decide) (by decide) (by decide)]
  decide

theorem w21_2157 : Wcount (odd 4 6 8) = 12293339190790023 := by
  rw [product 4 6 8 (by decide) (by decide) (by decide)]
  decide

theorem w21_2160 : Wcount (odd 4 7 7) = 8228962527813939 := by
  rw [product 4 7 7 (by decide) (by decide) (by decide)]
  decide

theorem w21_2284 : Wcount (odd 5 5 8) = 7728436059618819 := by
  rw [product 5 5 8 (by decide) (by decide) (by decide)]
  decide

theorem w21_2288 : Wcount (odd 5 6 7) = 3372202860738867 := by
  rw [product 5 6 7 (by decide) (by decide) (by decide)]
  decide

theorem w21_2340 : Wcount (odd 6 6 6) = 2198166306322167 := by
  rw [product 6 6 6 (by decide) (by decide) (by decide)]
  decide

theorem w20_553 : Wcount (odd 1 8 8) = 186385075975177641 := by
  rw [product 1 8 8 (by decide) (by decide) (by decide)]
  decide

theorem w20_1183 : Wcount (odd 2 7 8) = 7939210320820683 := by
  rw [product 2 7 8 (by decide) (by decide) (by decide)]
  decide

theorem w20_1558 : Wcount (odd 3 6 8) = 1066545409246623 := by
  rw [product 3 6 8 (by decide) (by decide) (by decide)]
  decide

theorem w20_1561 : Wcount (odd 3 7 7) = 713928255837739 := by
  rw [product 3 7 7 (by decide) (by decide) (by decide)]
  decide

theorem w20_1754 : Wcount (odd 4 5 8) = 400030134024231 := by
  rw [product 4 5 8 (by decide) (by decide) (by decide)]
  decide

theorem w20_1758 : Wcount (odd 4 6 7) = 174547961829783 := by
  rw [product 4 6 7 (by decide) (by decide) (by decide)]
  decide

theorem w20_1843 : Wcount (odd 5 5 7) = 109732818838099 := by
  rw [product 5 5 7 (by decide) (by decide) (by decide)]
  decide

theorem w20_1846 : Wcount (odd 5 6 6) = 71529203618199 := by
  rw [product 5 6 6 (by decide) (by decide) (by decide)]
  decide

end T21.Rows
