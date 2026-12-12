import Grouping
import Partition

/-!
# The Stirling transform on actual topology spaces

Here the second-kind Stirling number is defined by counting partitions.
The formula is independent of the data tables and of Arithmetic.lean.
It also applies to zero labels. The enumerations are used to prove
cardinality identities, not to evaluate the large counts by brute force.
-/
namespace T21.Transform

open T21.Pivot T21.General T21.Partition T21.Grouping

private def labels (n : Nat) := List.ofFn fun i : Fin n => i
private theorem covers (n : Nat) : ∀ i : Fin n, i ∈ labels n :=
  fun i => List.mem_ofFn.mpr ⟨i,rfl⟩

noncomputable def partitions (n : Nat) : Enumeration (Setoid (Fin n)) :=
  Classical.choice (finite_partitions (labels n) (covers n))

noncomputable def classes {n : Nat} (s : Setoid (Fin n)) : Enumeration (Quotient s) :=
  Classical.choice (Enumeration.exists_of_list _ (cover_quotient (labels n) (covers n) s))

noncomputable def size {n : Nat} (s : Setoid (Fin n)) : Nat :=
  (classes s).items.length

theorem size_le {n : Nat} (s : Setoid (Fin n)) : size s ≤ n := by
  have h := enum_card_le (classes s) _ (cover_quotient (labels n) (covers n) s)
  simpa [labels, size] using h

/-- The number of partitions of the n labels into k nonempty, unlabeled blocks. -/
noncomputable def stirling (n k : Nat) : Nat :=
  ((partitions n).items.filter (fun s => decide (size s = k))).length

/-- Quotient labels can be renamed without changing the number of orders. -/
theorem contribution {n : Nat} (s : Setoid (Fin n)) :
    count (offDiagonal (Quotient s)) = posets (size s) :=
  (posets_count_on (enumFin (classes s))).symm

/-- Every finite topology is counted exactly once, including on the empty set. -/
theorem stirling_transform (n : Nat) :
    topologies n = ((List.range (n+1)).map (fun k => stirling n k * posets k)).sum := by
  rw [sum_over_partitions (partitions n)]
  have e : (fun s : Setoid (Fin n) => count (offDiagonal (Quotient s))) =
      (fun s => posets (size s)) := funext contribution
  rw [e]
  exact group_sum (partitions n).items size posets n size_le

/-- Starting point for optional-graph deletion at every size. -/
theorem graph_transform (n : Nat) :
    topologies n = ((List.range (n+1)).map
      (fun k => stirling n k * count (offDiagonal (Fin k)))).sum := by
  rw [stirling_transform]
  simp only [posets_count]

end T21.Transform
