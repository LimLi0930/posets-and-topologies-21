import Three
import Small

/-!
# Small end-to-end results

These theorems do not import the numerical inputs or the W tables.
-/
namespace T21.Examples

open T21.Partition T21.General T21.Transform T21.Pivot

theorem zero_blocks (n : Nat) : stirling (n+1) 0 = 0 := by
  unfold stirling
  rw [List.filter_eq_nil_iff.mpr, List.length_nil]
  intro s _
  have pos : 0 < size s :=
    List.length_pos_of_mem ((classes s).all (Quotient.mk s 0))
  simp [Nat.ne_of_gt pos]

def allTogether (n : Nat) : Setoid (Fin (n+1)) where
  r _ _ := True
  iseqv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩

theorem only_one {n : Nat} (s : Setoid (Fin (n+1))) :
    size s = 1 ↔ s = allTogether n := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp (show (classes s).items.length = 1 from h)
    have eq (x : Fin (n+1)) : Quotient.mk s x = q := by
      have m := (classes s).all (Quotient.mk s x)
      rw [hq] at m
      exact List.mem_singleton.mp m
    have hr : s.r = (allTogether n).r := by
      funext x y
      exact propext ⟨fun _ => trivial, fun _ => Quotient.exact ((eq x).trans (eq y).symm)⟩
    cases s; cases hr; rfl
  · rintro rfl
    let e : Enumeration (Quotient (allTogether n)) := {
      items := [Quotient.mk (allTogether n) 0]
      unique := by simp
      all := Quotient.ind fun _ => List.mem_singleton.mpr (Quotient.sound trivial) }
    exact Enumeration.same_size (classes _) e

theorem one_block (n : Nat) : stirling (n+1) 1 = 1 := by
  let ys := (partitions (n+1)).items.filter (fun s => decide (size s = 1))
  have nd : ys.Nodup := List.filter_sublist.nodup (partitions (n+1)).unique
  have mem (s) : s ∈ ys ↔ s = allTogether n := by
    simp [ys, (partitions _).all, only_one]
  change ys.length = 1
  suffices aux : ∀ zs : List (Setoid (Fin (n+1))), zs.Nodup →
      (∀ s, s ∈ zs ↔ s = allTogether n) → zs.length = 1 from aux ys nd mem
  intro zs nd mem
  have ha := (mem (allTogether n)).mpr rfl
  cases zs with
  | nil => cases ha
  | cons b tail =>
    cases tail with
    | nil => rfl
    | cons c tail =>
      have hbc := ((mem b).mp (by simp)).trans ((mem c).mp (by simp)).symm
      exact False.elim ((List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl hbc)))

theorem zero : topologies 0 = 1 := by
  rw [stirling_transform, show List.range 1 = [0] by rfl]
  simp [stirling_self, posets_zero]

theorem one : topologies 1 = 1 := by
  rw [stirling_transform, show List.range 2 = [0,1] by rfl]
  simp [zero_blocks 0, stirling_self, posets_one]

theorem two : topologies 2 = 4 := by
  rw [stirling_transform, show List.range 3 = [0,1,2] by rfl]
  simp [zero_blocks 1, one_block 1, stirling_self, posets_one, posets_two]

theorem three : topologies 3 = 29 := by
  rw [stirling_transform, show List.range 4 = [0,1,2,3] by rfl]
  simp [zero_blocks 2, one_block 2, stirling_three_two, stirling_self,
    posets_one, posets_two, posets_three]

end T21.Examples
