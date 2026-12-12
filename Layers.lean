import General
import Grouping

/-!
# Counting labeled orders by the number of minimal elements

Each layer filters the same complete duplicate-free enumeration used by
`General.posets`. The zero layer vanishes on every nonempty label set.
-/
namespace T21.Layers

open T21.General

variable {V : Type} {n : Nat}

def Minimal (P : Poset V) (x : V) : Prop :=
  ∀ y, P.le y x → y = x

noncomputable def minima (P : Poset (Fin n)) : List (Fin n) := by
  classical
  exact (List.ofFn (fun i : Fin n => i)).filter (fun i => decide (Minimal P i))

theorem mem_minima (P : Poset (Fin n)) (x : Fin n) :
    x ∈ minima P ↔ Minimal P x := by
  have h : x ∈ List.ofFn (fun i : Fin n => i) := List.mem_ofFn.mpr ⟨x, rfl⟩
  simp [minima, h]

theorem minima_nodup (P : Poset (Fin n)) : (minima P).Nodup := by
  unfold minima
  apply List.Pairwise.filter
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [List.getElem_ofFn]
  intro eq
  exact Nat.ne_of_lt hij (congrArg Fin.val eq)

theorem minima_le (P : Poset (Fin n)) : (minima P).length ≤ n := by
  unfold minima
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

noncomputable def layer (n k : Nat) : Nat :=
  ((Classical.choice (poset_finite n)).items.filter fun P =>
    decide ((minima P).length = k)).length

private theorem sum_ones (xs : List V) :
    (xs.map (fun _ => 1 : V → Nat)).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_comm]

theorem sum_layers (n : Nat) :
    posets n = ((List.range (n+1)).map (layer n)).sum := by
  have h := T21.Grouping.group_sum (Classical.choice (poset_finite n)).items
    (fun P => (minima P).length) (fun _ => 1) n minima_le
  simp only [Nat.mul_one, sum_ones] at h
  exact h

/-- Starting at x, descend until no label in xs lies strictly below the result. -/
theorem descend (P : Poset V) (xs : List V) (x : V) :
    ∃ y, P.le y x ∧ ∀ z, z ∈ xs → P.le z y → z = y := by
  induction xs generalizing x with
  | nil => exact ⟨x, P.refl x, by simp⟩
  | cons a xs ih =>
    by_cases h : P.le a x
    · obtain ⟨y, ya, m⟩ := ih a
      refine ⟨y, P.trans y a x ya h, ?_⟩
      intro z hz zy
      rcases List.mem_cons.mp hz with rfl | hz
      · exact P.antisymm _ _ zy ya
      · exact m z hz zy
    · obtain ⟨y, yx, m⟩ := ih x
      refine ⟨y, yx, ?_⟩
      intro z hz zy
      rcases List.mem_cons.mp hz with rfl | hz
      · exact False.elim (h (P.trans _ _ _ zy yx))
      · exact m z hz zy

theorem minima_pos (P : Poset (Fin (n+1))) : 0 < (minima P).length := by
  obtain ⟨y, _, m⟩ := descend P (List.ofFn (fun i : Fin (n+1) => i)) 0
  apply List.length_pos_of_mem ((mem_minima P y).mpr ?_)
  exact fun z => m z (List.mem_ofFn.mpr ⟨z, rfl⟩)

theorem no_empty (n : Nat) : layer (n+1) 0 = 0 := by
  unfold layer
  rw [List.filter_eq_nil_iff.mpr, List.length_nil]
  intro P _
  simp [Nat.ne_of_gt (minima_pos P)]

end T21.Layers
