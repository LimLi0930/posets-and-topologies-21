import Multinomial
import Wheels

/-!
# Grouping the two-element antichain count by seven sizes

This sum is taken over all ordered tuples, before choosing orbit
representatives. Each weight is the exact multinomial multiplicity.
-/

namespace T21.WheelSum

open T21.Pivot T21.Rotation T21.GroupSizes T21.Multinomial
open T21.Subsets (labels labels_length)
open T21.Colors (Color)
open T21.Arithmetic (factorial binom)

variable {V : Type} {n k : Nat}

private theorem total_add (f g : Fin k → Nat) :
    total (fun i => f i + g i) = total f + total g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [total, ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem sizes_total (e : Enumeration V) (c : V → Color) :
    total (sizes e c) = e.items.length := by
  let tally := fun (xs : List V) (i : Color) =>
    (xs.filter (fun x => decide (c x = i))).length
  suffices h : ∀ xs, total (tally xs) = xs.length from h e.items
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have add : tally (x :: xs) = fun i => (if c x = i then 1 else 0) + tally xs i := by
      funext i
      by_cases h : c x = i <;> simp [tally, List.filter_cons, h, Nat.add_comm]
    have one : ∀ j : Color, total (fun i => if j = i then 1 else 0) = 1 := by decide
    rw [add, total_add (fun i => if c x = i then 1 else 0) (tally xs), one, ih,
      List.length_cons, Nat.add_comm]

abbrev Tuple (n : Nat) := {m : Color → Nat // total m = n}

def profile (c : Fin n → Color) : Tuple n :=
  ⟨sizes (labels n) c, (sizes_total _ _).trans (labels_length _)⟩

theorem profile_iff (c : Fin n → Color) (m : Tuple n) :
    profile c = m ↔ agrees m.val c := by
  constructor
  · rintro rfl i
    exact size_agrees c i
  · intro h
    apply Subtype.ext
    funext i
    exact (size_agrees _ _).symm.trans (h i)

def byTuple (n : Nat) :
    Bijection (Fin n → Color) ((m : Tuple n) × Exact n m.val) where
  toFun c := ⟨profile c, c, (profile_iff c _).mp rfl⟩
  invFun t := t.snd.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨m, ⟨c,h⟩⟩
    have e := (profile_iff c m).mpr h
    subst m
    rfl

/-- Every nonnegative tuple of total n occurs. -/
theorem profiles (n : Nat) : Nonempty (Enumeration (Tuple n)) := by
  let cs := Marked.vectors (labels 7) n
  apply Enumeration.exists_of_list (cs.items.map profile)
  intro m
  have pos : 0 < (colorings n m.val).items.length := by
    have h := Marked.factorial_pos n
    rw [← exact_product n m.val m.property] at h
    exact (Nat.pos_of_mul_pos_right h)
  obtain ⟨c,_⟩ := List.exists_mem_of_length_pos pos
  exact List.mem_map.mpr ⟨c.val, cs.all _, (profile_iff _ _).mpr c.property⟩

/-- A sum over an enumeration is unchanged by reordering the entries. -/
theorem sum_unique (e f : Enumeration V) (w : V → Nat) :
    (e.items.map w).sum = (f.items.map w).sum := by
  let ys := fun x => labels (w x)
  have h := Enumeration.same_size (e.sigma ys) (f.sigma ys)
  simpa only [Enumeration.sigma_size, ys, labels_length] using h

private theorem append (l r : List Nat) : (l ++ r).sum = l.sum + r.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => rw [List.cons_append, List.sum_cons, ih, List.sum_cons, Nat.add_assoc]

def weight (m : Tuple n) := factorial n / denominator m.val

theorem weighted_sum (cs : Enumeration (Fin n → Color)) (ms : Enumeration (Tuple n))
    (w : Tuple n → Nat) :
    (cs.items.map (fun c => w (profile c))).sum =
      (ms.items.map (fun m => weight m * w m)).sum := by
  let ys := fun m : Tuple n => colorings n m.val
  let xs := Enumeration.transport (byTuple n) (ms.sigma ys)
  rw [sum_unique cs xs]
  have mem (m : Tuple n) (c : Exact n m.val) : profile c.val = m :=
    (profile_iff _ _).mpr c.property
  change ((((ms.items.flatMap (fun m =>
      (ys m).items.map (fun c => (⟨m,c⟩ : (t : Tuple n) × Exact n t.val)))).map
      (byTuple n).invFun).map (fun c => w (profile c))).sum) = _
  induction ms.items with
  | nil => rfl
  | cons m l ih =>
    rw [List.flatMap_cons, List.map_append, List.map_append, append, ih,
      List.map_cons, List.sum_cons]
    congr 1
    rw [List.map_map, List.map_map]
    change ((ys m).items.map (fun c => w (profile c.val))).sum = _
    have eq : (fun c : Exact n m.val => w (profile c.val)) =
        Function.const (Exact n m.val) (w m) := funext fun c => congrArg w (mem m c)
    rw [eq, List.map_const, List.sum_replicate_nat]
    exact congrArg (· * w m) (multiplicity n _ m.property)

/-- The unweighted mass used for the coverage check of the table. -/
theorem mass (ms : Enumeration (Tuple n)) : (ms.items.map weight).sum = 7 ^ n := by
  let cs := Marked.vectors (labels 7) n
  have h := weighted_sum cs ms (fun _ => 1)
  have eq : (fun _ : Fin n → Color => 1) = Function.const _ (1 : Nat) := rfl
  simp only [eq, List.map_const, List.sum_replicate_nat, Nat.mul_one, cs,
    Marked.vectors_size, labels_length] at h
  exact h.symm

theorem pairs_by_size (ms : Enumeration (Tuple n)) :
    Antichains.total (n+2) 2 = binom (n+2) 2 *
      (ms.items.map (fun m => weight m * Wcount m.val)).sum := by
  let cs := Marked.vectors (labels 7) n
  have eq (c : Fin n → Color) :
      count (wheel (c ∘ (VerifiedCounts.numbering n).toFun)) = Wcount (profile c).val :=
    (count_bijection (rename (VerifiedCounts.numbering n) (fun _ => rfl))).trans
      (count_of_sizes (labels n) c)
  rw [Wheels.pairs, Wheels.colorings, Enumeration.transport, List.map_map]
  change binom (n+2) 2 * (cs.items.map (fun c =>
    count (wheel (c ∘ (VerifiedCounts.numbering n).toFun)))).sum = _
  simp only [eq]
  exact congrArg (_ * ·) (weighted_sum cs ms (fun m => Wcount m.val))

/-- The three-minimum layer reduces to the weighted sum over ordered
seven-tuples on 18 labels. No graph values are assumed in this identity. -/
theorem layer_three (ms : Enumeration (Tuple 18)) :
    3 * Layers.layer 21 3 = 21 * (binom 20 2 *
      (ms.items.map (fun m => weight m * Wcount m.val)).sum) :=
  Antichains.three.trans (congrArg (21 * ·) (pairs_by_size ms))

end T21.WheelSum
