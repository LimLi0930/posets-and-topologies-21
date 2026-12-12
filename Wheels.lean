import Rotation
import Marked
import Replay

/-!
# From actual two-element antichains to executable wheel graphs

The distinguished labels are fixed before removing them. Each unlabeled
choice of the two distinguished positions counts once, so the multiplier
is the binomial coefficient. Every remaining vertex has a label.
-/
namespace T21.Wheels

open T21.FirstLayers T21.Pivot T21.Colors T21.VerifiedCounts
open T21.Rotation T21.Subsets
variable {m : Nat}

def special : (Bool ⊕ Labels m) → Prop
  | .inl _ => True
  | .inr _ => False

def slots (m : Nat) : Bijection (Bool ⊕ Labels m) (Minima.Slots (Fin m) 2) where
  toFun
    | .inl false => none
    | .inl true => some none
    | .inr x => some (some ((numbering m).toFun x))
  invFun
    | none => .inl false
    | some none => .inl true
    | some (some x) => .inr ((numbering m).invFun x)
  left_inv := by
    rintro ((_ | _) | x)
    · rfl
    · rfl
    · simp [(numbering m).left_inv]
  right_inv := by
    rintro (_ | (_ | x))
    · rfl
    · rfl
    · simp [(numbering m).right_inv]

def identify (m : Nat) : Bijection (Target m 2) (Pair (Labels m)) := by
  refine comp (Antichains.rename (slots m) (p := special) ?_) ?_
  · rintro ((_ | _) | x) <;> exact Iff.rfl
  apply comp (Antichains.asStrict special)
  apply lift (identityIso _)
  intro R
  constructor
  · exact fun h i j => h (.inl i) (.inl j) trivial trivial
  · rintro h (a|a) (b|b) ha hb
    · exact h a b
    · exact False.elim hb
    · exact False.elim ha
    · exact False.elim ha

def colorings (m : Nat) : Enumeration (Labels m → Color) :=
  Enumeration.transport
    { toFun := fun c => c ∘ (numbering m).invFun
      invFun := fun c => c ∘ (numbering m).toFun
      left_inv := fun _ => by funext x; simp [(numbering m).left_inv]
      right_inv := fun _ => by funext x; simp [(numbering m).right_inv] }
    (Marked.vectors (labels 7) m)

theorem colorings_size (m : Nat) : (colorings m).items.length = 7 ^ m := by
  rw [colorings, Enumeration.transport, List.length_map, Marked.vectors_size, labels_length]

theorem pairs (m : Nat) :
    Antichains.total (m+2) 2 = Arithmetic.binom (m+2) 2 *
      ((colorings m).items.map (fun c => count (wheel c))).sum := by
  let e := Enumeration.transport (rev (identify m)) (Antichains.prescribed m 2)
  let xs := Enumeration.transport (numbering m) (labels m)
  have h := wheel_count xs.items xs.all e (colorings m)
  rw [Antichains.total_formula, Marked.choose_eq_binom, ← h]
  exact congrArg (_ * ·) (List.length_map _).symm

def graphOf (c : Labels m → Color) : Graph m :=
  fun i j => decide (wheelArc (c i) (c j))

theorem graph_correct (c : Labels m → Color) : wheel c = arcs (graphOf c) := by
  funext i j
  simp [Rotation.wheel, wheelArc, arcs, graphOf, and_comm]

theorem value (c : Labels m → Color) : count (wheel c) = solve m (graphOf c) := by
  rw [graph_correct]
  exact solve_correct m _ (wheelInterval c) ((wheel_optional c).trans (graph_correct c))

theorem certified (c : Labels m → Color) (v : Nat) (xs : List Replay.Node)
    (h : Replay.accepts (graphOf c) v xs = true) : count (wheel c) = v := by
  rw [value]
  exact Replay.accepts_sound h

def run (m : Nat) : Nat :=
  Arithmetic.binom (m+2) 2 * ((colorings m).items.map (fun c => solve m (graphOf c))).sum

theorem correct (m : Nat) : Antichains.total (m+2) 2 = run m := by
  rw [pairs, run]
  simp only [value]

theorem layer_three : 3 * Layers.layer 21 3 = 21 * run 18 :=
  Antichains.three.trans (congrArg (21 * ·) (correct 18))

theorem four : Antichains.total 4 2 = 522 := by
  rw [correct 2]
  decide +kernel

end T21.Wheels
