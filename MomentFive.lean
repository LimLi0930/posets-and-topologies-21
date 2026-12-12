import MomentFast

/-!
# Ideal counts after adjoining one point

For a new point with strict lower set d and complement z of its strict
upper set, the ideals omitting the point are exactly the old ideals
contained in z. Those containing it correspond to old ideals containing d.
-/
namespace T21.MomentFive
open T21.MomentInputs T21.MomentFast T21.Marked
variable {n : Nat}

def submask (a b : Mask n) : Bool :=
  every n fun i => !a i || b i

def nextCount (r : Matrix n) (d z : Mask n) : Nat :=
  let ds := lowerSets r
  (ds.filter (fun x => submask x z)).length + (ds.filter (submask d)).length

def next (n k : Nat) : Nat :=
  ((generate n).map fun r =>
    let ds := lowerSets r
    (ds.map fun d =>
      ((ds.filter (allowed r d)).map fun z => nextCount r d z ^ k).sum).sum).sum


def prepend (b : Bool) (u : Mask n) : Mask (n+1) :=
  Fin.cases (motive := fun _ => Bool) b u

theorem masks_step (n : Nat) :
    (masks (n+1)).items =
      (masks n).items.map (prepend false) ++ (masks n).items.map (prepend true) := by
  let f := (cons Bool n).invFun
  let t (b : Bool) := (masks n).items.map (fun v => (⟨b, v⟩ : (_ : Bool) × Mask n))
  change (t false ++ (t true ++ [])).map f = _
  rw [List.append_nil, List.map_append]
  unfold t
  rw [List.map_map, List.map_map]
  rfl

theorem submask_ok (a b : Mask n) :
    submask a b = true ↔ ∀ i, a i = true → b i = true := by
  simp only [submask, every_ok, Bool.or_eq_true, negBool]
  constructor
  · exact fun h i t => (h i).resolve_left (fun e => e t)
  · intro h i
    by_cases e : a i = true
    · exact .inr (h i e)
    · exact .inl e

theorem absent (r : Matrix n) (d z u : Mask n) :
    closed (extend r d z) (prepend false u) ↔
      submask u z = true ∧ closed r u := by
  rw [submask_ok]
  constructor
  · intro h
    refine ⟨?_,fun x y => h x.succ y.succ⟩
    intro i hi
    apply Classical.byContradiction
    intro e
    have a : extend r d z 0 i.succ = true := by
      change (!z i) = true
      exact (negBool _).mpr e
    exact Bool.false_ne_true (h 0 _ a hi)
  · rintro ⟨f,g⟩ x y
    induction x using Fin.cases <;> induction y using Fin.cases <;> intro a b
    · exact b
    · rename_i y
      exact False.elim ((negBool _).mp a (f y b))
    · exact False.elim (Bool.false_ne_true b)
    · exact g _ _ a b

theorem present (r : Matrix n) (d z u : Mask n) :
    closed (extend r d z) (prepend true u) ↔
      submask d u = true ∧ closed r u := by
  rw [submask_ok]
  constructor
  · intro h
    exact ⟨fun i p => h i.succ 0 p rfl, fun x y => h x.succ y.succ⟩
  · rintro ⟨f,g⟩ x y
    induction x using Fin.cases <;> induction y using Fin.cases <;> intro a b
    · rfl
    · rfl
    · exact f _ a
    · exact g _ _ a b

theorem count_extension (r : Matrix n) (d z : Mask n) :
    (lowerSets (extend r d z)).length = nextCount r d z := by
  simp only [nextCount, lowerSets]
  rw [masks_step, List.filter_append, List.length_append,
    List.filter_map, List.filter_map, List.length_map, List.length_map,
    List.filter_filter, List.filter_filter]
  congr 2
  · apply List.filter_congr
    intro u _
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, checkIdeal_ok, Bool.and_eq_true, absent]
  · apply List.filter_congr
    intro u _
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, checkIdeal_ok, Bool.and_eq_true, present]

private theorem sum_append (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, List.sum_cons, ih, Nat.add_assoc]

private theorem sum_flat {V W : Type} (xs : List V) (f : V → List W) (g : W → Nat) :
    ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, sum_append, ih, List.map_cons, List.sum_cons]

theorem next_eq (n k : Nat) : moment (n+1) k = next n k := by
  rw [compute_eq, compute, generate, sum_flat]
  simp only [extensions, sum_flat, List.map_map, Function.comp_def, count_extension, next]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
theorem five : moment 5 16 = Arithmetic.g21 5 := by
  rw [next_eq 4]
  decide +kernel

theorem small (m : Nat) (h : m ≤ 5) : moment m (21-m) = Arithmetic.g21 m := by
  by_cases t : m ≤ 3
  · exact MomentInputs.small m t
  have e : m = 4 ∨ m = 5 := by omega
  rcases e with rfl | rfl
  · exact MomentFast.four
  · exact five

theorem upper (k : Nat) (lo : 16 ≤ k) (hi : k ≤ 21) :
    moment (21-k) k = Arithmetic.g21 (21-k) := by
  have h := small (21-k) (by omega)
  rwa [show 21-(21-k) = k by omega] at h

end T21.MomentFive
