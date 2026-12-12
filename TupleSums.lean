import WheelSum
import WheelWeights
import WheelFour

/-!
# Ordered tuple sums for three- and four-element antichains

Triples use the number of choices of a center vertex. For four labels,
fix the colors of the two additional labels before grouping the rest.
The signed score is applied only after the natural-number inner sum.
-/

namespace T21.TupleSums

open T21.Pivot T21.Rotation T21.GroupSizes T21.WheelSum T21.VerifiedCounts
open T21.Subsets (labels)
open T21.Colors (Color)
open T21.Arithmetic (binom)

variable {n : Nat}

private theorem counted (c : Fin n → Color) :
    count (wheel (c ∘ (numbering n).toFun)) = Wcount (profile c).val :=
  (count_bijection (rename (numbering n) (fun _ => rfl))).trans
    (count_of_sizes (labels n) c)

private theorem sizes_pull (c : Fin n → Color) :
    sizes (WheelTriples.points n) (c ∘ (numbering n).toFun) = (profile c).val := by
  funext i
  simp [sizes, WheelTriples.points, Enumeration.transport, List.filter_map,
    Function.comp_def, (numbering n).right_inv, profile]

noncomputable def centers (ms : Enumeration (Tuple n)) : Nat :=
  (ms.items.map (fun t => weight t * (t.val 0 * Wcount t.val))).sum

theorem centers_eq (ms : Enumeration (Tuple n)) :
    WheelWeights.weighted n = centers ms := by
  rw [WheelWeights.weighted, Wheels.colorings, Enumeration.transport, List.map_map]
  change ((Marked.vectors (labels 7) n).items.map (fun c =>
    sizes (WheelTriples.points n) (c ∘ (numbering n).toFun) 0 *
      count (wheel (c ∘ (numbering n).toFun)))).sum = _
  simp only [sizes_pull, counted]
  exact weighted_sum _ ms (fun t => t.val 0 * Wcount t.val)

theorem triples (ms : Enumeration (Tuple (n+1))) :
    6 * Antichains.total (n+3) 3 = (n+3) * (n+2) * centers ms := by
  rw [WheelWeights.six, centers_eq ms]

/-- Increment the class of one prescribed label. -/
def add (a : Color) (m : Color → Nat) (i : Color) : Nat :=
  if a = i then m i + 1 else m i

private def cons (a : Color) (c : Fin n → Color) : Fin (n+1) → Color :=
  Fin.cases (motive := fun _ => Color) a c

private theorem profile_cons (a : Color) (c : Fin n → Color) :
    (profile (cons a c)).val = add a (profile c).val := by
  funext i
  have eq : (labels (n+1)).items = 0 :: (labels n).items.map Fin.succ := by
    simp [labels, List.ofFn_succ]
    apply List.ext_getElem
    · simp
    · intro j hj hk
      simp
  change sizes (labels (n+1)) (cons a c) i = add a (sizes (labels n) c) i
  unfold sizes
  rw [eq, List.filter_cons, List.filter_map]
  by_cases h : a = i <;> simp [add, cons, Function.comp_def, h]

private theorem append (l r : List Int) : (l ++ r).sum = l.sum + r.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => rw [List.cons_append, List.sum_cons, ih, List.sum_cons, Int.add_assoc]

private theorem sum_cons (w : (Fin (n+1) → Color) → Int) :
    ((Marked.vectors (labels 7) (n+1)).items.map w).sum =
      ((labels 7).items.map (fun a =>
        ((Marked.vectors (labels 7) n).items.map (fun c => w (cons a c))).sum)).sum := by
  let cs := Marked.vectors (labels 7) n
  rw [Marked.vectors, Enumeration.transport, List.map_map]
  change (((labels 7).items.flatMap (fun a => cs.items.map
    (fun c => (⟨a,c⟩ : (_ : Color) × (Fin n → Color))))).map _).sum = _
  induction (labels 7).items with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons, List.map_append, append, ih, List.map_cons, List.sum_cons,
      List.map_map]
    rfl

private theorem scale {A : Type} (r : Int) (xs : List A) (w : A → Nat) :
    (xs.map (fun x => r * (w x : Int))).sum = r * ((xs.map w).sum : Int) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons,
      Int.natCast_add, Int.mul_add]

/-- The two fixed colors are added to the tuple of the n free labels. -/
noncomputable def block (ms : Enumeration (Tuple n)) (a b : Color) : Nat :=
  (ms.items.map (fun t => weight t * Wcount (add a (add b t.val)))).sum

noncomputable def doubled (ms : Enumeration (Tuple n)) : Int :=
  ((labels 7).items.map (fun a =>
    ((labels 7).items.map (fun b => WheelFour.score a b * (block ms a b : Int))).sum)).sum

private theorem group_block (ms : Enumeration (Tuple n)) (a b : Color) :
    ((Marked.vectors (labels 7) n).items.map (fun c =>
      WheelFour.score a b * (Wcount (add a (add b (profile c).val)) : Int))).sum =
        WheelFour.score a b * (block ms a b : Int) := by
  let w := fun t : Tuple n => Wcount (add a (add b t.val))
  rw [scale _ _ (fun c => w (profile c)), weighted_sum _ ms w]
  rfl

theorem doubled_eq (ms : Enumeration (Tuple n)) :
    WheelFour.doubled n = doubled ms := by
  rw [WheelFour.doubled, Wheels.colorings, Enumeration.transport, List.map_map]
  change ((Marked.vectors (labels 7) (n+2)).items.map (fun c =>
    WheelFour.coefficient (m := n) (c ∘ (numbering (n+2)).toFun) *
      (solve (n+2) (Wheels.graphOf (c ∘ (numbering (n+2)).toFun)) : Int))).sum = _
  simp only [← Wheels.value, counted]
  rw [sum_cons, doubled]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [sum_cons]
  congr 1
  apply List.map_congr_left
  intro b _
  have fixed (c : Fin n → Color) :
      WheelFour.coefficient (m := n) (cons a (cons b c) ∘ (numbering (n+2)).toFun) =
        WheelFour.score a b := rfl
  simp only [profile_cons, fixed]
  exact group_block ms a b

/-- The integer sum is nonnegative and even by the four-label identity. -/
theorem doubled_exact (ms : Enumeration (Tuple n)) :
    doubled ms = 2 * ((Antichains.prescribed n 4).items.length : Int) :=
  (doubled_eq ms).symm.trans (WheelFour.fixed n)

theorem quadruples (ms : Enumeration (Tuple n)) :
    Antichains.total (n+4) 4 = binom (n+4) 4 * ((doubled ms).toNat / 2) := by
  rw [WheelFour.correct, WheelFour.run, doubled_eq ms]

theorem layer_four (ms : Enumeration (Tuple 18)) :
    6 * (4 * Layers.layer 21 4) = 21 * (20 * 19 * centers ms) := by
  rw [Antichains.four, Nat.mul_left_comm 6 21, triples (n := 17) ms]

theorem layer_five (ms : Enumeration (Tuple 16)) :
    5 * Layers.layer 21 5 = 21 * (binom 20 4 * ((doubled ms).toNat / 2)) :=
  Antichains.five.trans (congrArg (21 * ·) (quadruples ms))

end T21.TupleSums
