import Wheels
import GroupSizes

/-!
# Three-element antichains from centered wheel colorings

Two labels are fixed as an incomparable pair. The third must be incomparable
with both, which is exactly the center color on that label.
-/
namespace T21.WheelTriples

open T21.FirstLayers T21.Pivot T21.Colors T21.VerifiedCounts
open T21.Rotation T21.Subsets T21.GroupSizes
variable {V : Type} {m : Nat}

def special : (Bool ⊕ Option V) → Prop
  | .inl _ => True
  | .inr none => True
  | .inr (some _) => False

def slots (m : Nat) :
    Bijection (Bool ⊕ Option (Labels m)) (Minima.Slots (Fin m) 3) where
  toFun
    | .inl false => none
    | .inl true => some none
    | .inr none => some (some none)
    | .inr (some x) => some (some (some ((numbering m).toFun x)))
  invFun
    | none => .inl false
    | some none => .inl true
    | some (some none) => .inr none
    | some (some (some x)) => .inr (some ((numbering m).invFun x))
  left_inv := by
    rintro ((_ | _) | (_ | x)) <;> simp [(numbering m).left_inv]
  right_inv := by
    rintro (_ | (_ | (_ | x))) <;> simp [(numbering m).right_inv]

theorem center_iff (p : Pair V) (x : V) :
    coloring p x = 0 ↔
      (∀ i, ¬ p.val.lt (.inr x) (.inl i)) ∧ (∀ i, ¬ p.val.lt (.inl i) (.inr x)) := by
  have table : ∀ u : Color, u = 0 ↔ (∀ i, ¬below u i) ∧ (∀ i, ¬above u i) := by decide
  simp only [table (coloring p x), below_iff, above_iff]

theorem anti_iff (p : Pair (Option V)) :
    Antichains.anti special p.val ↔ coloring p none = 0 := by
  rw [center_iff]
  constructor
  · exact fun h => ⟨fun i => h (.inr none) (.inl i) trivial trivial,
      fun i => h (.inl i) (.inr none) trivial trivial⟩
  · rintro ⟨left,right⟩ (i | (_ | x)) (j | (_ | y)) a b
    · exact p.property i j
    · exact right i
    · exact False.elim b
    · exact left j
    · exact p.val.irrefl _
    · exact False.elim b
    · exact False.elim a
    · exact False.elim a
    · exact False.elim a

noncomputable def centerPair (V : Type) :
    Bijection {R : General.Strict (Bool ⊕ Option V) // Antichains.anti special R}
      {p : Pair (Option V) // coloring p none = 0} where
  toFun R := ⟨⟨R.val, fun i j => R.property (.inl i) (.inl j) trivial trivial⟩,
    (anti_iff _).mp R.property⟩
  invFun p := ⟨p.val.val, (anti_iff _).mpr p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Coded (V : Type) := (c : V → Color) × Selection (wheel c)

abbrev FixedAt (i : V) := {a : Coded V // a.fst i = 0}

def rotateAll (V : Type) :
    Bijection ((c : V → Color) × Selection (graph c)) (Coded V) where
  toFun p := ⟨p.fst, (rotate p.fst).toFun p.snd⟩
  invFun p := ⟨p.fst, (rotate p.fst).invFun p.snd⟩
  left_inv p := by rw [(rotate p.fst).left_inv]
  right_inv p := by rw [(rotate p.fst).right_inv]

noncomputable def identify (m : Nat) :
    Bijection (Target m 3) (FixedAt (none : Option (Labels m))) := by
  refine comp (Antichains.rename (slots m) (p := special) ?_) ?_
  · rintro ((_ | _) | (_ | x)) <;> exact Iff.rfl
  apply comp (Antichains.asStrict special)
  apply comp (centerPair (Labels m))
  exact lift (comp (fixed_pair _) (rotateAll _)) (fun _ => Iff.rfl)

abbrev Centered (i : V) := {c : V → Color // c i = 0}

def separate (i : V) :
    Bijection (FixedAt i) ((c : Centered i) × Selection (wheel c.val)) where
  toFun p := ⟨⟨p.val.fst, p.property⟩, p.val.snd⟩
  invFun p := ⟨⟨p.fst.val,p.snd⟩,p.fst.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def center (c : V → Color) : Option V → Color
  | none => 0
  | some v => c v

def head (V : Type) : Bijection (Centered (none : Option V)) (V → Color) where
  toFun p x := p.val (some x)
  invFun c := ⟨center c,rfl⟩
  left_inv p := by
    apply Subtype.ext
    funext x
    cases x with
    | none => exact p.property.symm
    | some x => rfl
  right_inv _ := rfl

def points (m : Nat) : Enumeration (Labels m) :=
  Enumeration.transport (numbering m) (labels m)

theorem points_size (m : Nat) : (points m).items.length = m := by
  rw [points, Enumeration.transport, List.length_map, labels_length]

noncomputable def selections (e : Enumeration V) (c : V → Color) :
    Enumeration (Selection (wheel c)) :=
  Classical.choice (Enumeration.selections _ e.all (wheel c))

theorem fixed_count (e : Enumeration V) (i : V) (xs : Enumeration (FixedAt i))
    (cs : Enumeration (Centered i)) :
    xs.items.length = (cs.items.map (fun c => count (wheel c.val))).sum := by
  let ys := fun c : Centered i => selections e c.val
  rw [Enumeration.same_size xs (Enumeration.transport (separate i) (cs.sigma ys))]
  change ((cs.sigma ys).items.map _).length = _
  rw [List.length_map, Enumeration.sigma_size]
  have eq : (fun c => (ys c).items.length) = (fun c => count (wheel c.val)) :=
    funext fun c => (count_eq (ys c)).symm
  rw [eq]

/-- On the remaining m + 1 labels the first color is fixed to zero.
The other m labels take any of the seven colors independently. -/
theorem prescribed (m : Nat) :
    (Antichains.prescribed m 3).items.length =
      ((Wheels.colorings m).items.map (fun c => count (wheel (center c)))).sum := by
  let xs := Enumeration.transport (rev (identify m)) (Antichains.prescribed m 3)
  let cs := Enumeration.transport (head (Labels m)) (Wheels.colorings m)
  have h := fixed_count (points (m+1)) (none : Option (Labels m)) xs cs
  unfold xs cs at h
  simp only [Enumeration.transport, List.length_map, List.map_map] at h
  exact h

theorem triples (m : Nat) :
    Antichains.total (m+3) 3 = Arithmetic.binom (m+3) 3 *
      ((Wheels.colorings m).items.map (fun c => count (wheel (center c)))).sum := by
  rw [Antichains.total_formula, Marked.choose_eq_binom, prescribed]

def run (m : Nat) : Nat :=
  Arithmetic.binom (m+3) 3 * ((Wheels.colorings m).items.map
    (fun c => solve (m+1) (Wheels.graphOf (m := m+1) (center c)))).sum

theorem correct (m : Nat) : Antichains.total (m+3) 3 = run m := by
  rw [triples, run]
  simp only [Wheels.value (m := m+1)]

theorem layer_four : 4 * Layers.layer 21 4 = 21 * run 17 :=
  Antichains.four.trans (congrArg (21 * ·) (correct 17))

theorem small : Antichains.total 4 3 = 60 := by
  rw [correct 1]
  decide +kernel

end T21.WheelTriples
