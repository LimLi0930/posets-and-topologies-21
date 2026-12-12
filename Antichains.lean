import FirstLayers

/-!
# Antichain totals

An object consists of a subset of k labels together with a strict order
on all labels in which that subset is an antichain.
-/
namespace T21.Antichains

open T21.FirstLayers T21.Pivot T21.General T21.Subsets
open T21.Minima (MarkedOrder Slots fresh)
variable {V W : Type} {m n k : Nat}

abbrev Object (n k : Nat) := (s : Subset n k) × MarkedOrder (Fin n) s.val

def anti (p : V → Prop) (R : Strict V) :=
  ∀ x y, p x → p y → ¬ R.lt x y

def asStrict (p : V → Prop) : Bijection (MarkedOrder V p) {R : Strict V // anti p R} where
  toFun P := ⟨⟨P.lt, P.irr, fun _ _ _ => P.trans⟩, fun _ _ => P.anti⟩
  invFun Q := ⟨Q.val.lt, Q.val.irrefl, Q.val.trans _ _ _, Q.property _ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def markedEnum (f : Bijection V (Fin n)) (p : V → Prop) :
    Enumeration (MarkedOrder V p) :=
  let toPosets := comp (renameStrict f) (rev (posetStrict _))
  let orders := Enumeration.transport toPosets (Classical.choice (poset_finite n))
  Enumeration.transport (asStrict p) (restrict orders (anti p))

noncomputable def objects (n k : Nat) : Enumeration (Object n k) :=
  Enumeration.sigma (subsets n k) (fun s => markedEnum (identityIso _) s.val)

noncomputable def total (n k : Nat) : Nat := (objects n k).items.length

noncomputable def prescribed (m k : Nat) : Enumeration (Target m k) :=
  markedEnum (slotsFin (identityIso _) k) (fresh (Fin m) k)

def rename (f : Bijection V W) {p : V → Prop} {q : W → Prop}
    (h : ∀ x, p x ↔ q (f.toFun x)) :
    Bijection (MarkedOrder W q) (MarkedOrder V p) := by
  apply comp (asStrict q)
  refine comp (lift (renameStrict (rev f)) ?_) (rev (asStrict p))
  intro R
  change anti q R ↔ ∀ x y, p x → p y → ¬ R.lt (f.toFun x) (f.toFun y)
  constructor
  · exact fun u x y a b => u _ _ ((h x).mp a) ((h y).mp b)
  · intro u x y a b
    have z := u (f.invFun x) (f.invFun y)
    rw [h, h, f.right_inv, f.right_inv] at z
    exact z a b

def step (V : Type) (k : Nat) : Bijection (Option (Sum V (Fin k))) (Sum V (Fin (k+1))) where
  toFun
    | none => .inr 0
    | some (.inl x) => .inl x
    | some (.inr i) => .inr i.succ
  invFun
    | .inl x => some (.inl x)
    | .inr i => Fin.cases (motive := fun _ => Option (Sum V (Fin k))) none
        (fun j => some (.inr j)) i
  left_inv := by rintro (_ | (_ | _)) <;> rfl
  right_inv := by
    rintro (_ | i)
    · rfl
    · induction i using Fin.cases <;> rfl

def inBlock : Sum V (Fin k) → Prop
  | .inl _ => False
  | .inr _ => True

structure Naming (V : Type) (k : Nat) where
  f : Bijection (Slots V k) (Sum V (Fin k))
  ok : ∀ x, fresh V k x ↔ inBlock (f.toFun x)

def naming (V : Type) : (k : Nat) → Naming V k
  | 0 => {
    f := {
      toFun := Sum.inl
      invFun := Sum.elim id Fin.elim0
      left_inv _ := rfl
      right_inv := by rintro (_ | i); rfl; exact Fin.elim0 i }
    ok _ := Iff.rfl }
  | k+1 => {
    f := comp (optionIso (naming V k).f) (step V k)
    ok := by
      intro x
      change Option (Slots V k) at x
      cases x with
      | none => exact Iff.rfl
      | some x =>
        change fresh V k x ↔ inBlock ((step V k).toFun (some ((naming V k).f.toFun x)))
        rw [(naming V k).ok]
        cases (naming V k).f.toFun x <;> exact Iff.rfl }

noncomputable def toTarget (s : Subset n k) (h : m + k = n) :
    Bijection (MarkedOrder (Fin n) s.val) (Target m k) := by
  let f := naming (Fin m) k
  let g := split s.val (outside s h) (inside s)
  apply rename (comp f.f g)
  intro x
  change fresh (Fin m) k x ↔ s.val (g.toFun (f.f.toFun x))
  rw [f.ok]
  cases f.f.toFun x with
  | inl a => exact iff_of_false id ((outside s h).toFun a).property
  | inr b => exact iff_of_true trivial ((inside s).toFun b).property

theorem total_formula (m k : Nat) :
    total (m+k) k = choose (m+k) k * (prescribed m k).items.length := by
  rw [← subsets_length]
  exact uniform_sum (subsets (m+k) k) (fun s => toTarget s rfl) (prescribed m k)
    (identityIso _) (objects (m+k) k)

theorem choose_step (n k : Nat) :
    (k+1) * choose (n+1) (k+1) = (n+1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      have h : choose (n+1) 0 = 1 := rfl
      rw [choose_one, h, Nat.one_mul, Nat.mul_one]
    | succ k =>
      rw [choose, Nat.mul_add, ih (k+1),
        Nat.succ_mul (k+1) (choose (n+1) (k+1)), ih k,
        Nat.succ_mul (n+1), choose, Nat.mul_add]
      omega

/-- The total counts pairs of a labeled partial order and one of its
k-element antichains. This includes k = 0 and the empty label set. -/
theorem layer_antichains (m k : Nat) :
    (k+1) * Layers.layer (m+k+1) (k+1) = (m+k+1) * total (m+k) k := by
  rw [layer_formula (Nat.add_assoc m k 1).symm (prescribed m k), total_formula,
      ← Nat.mul_assoc, ← Nat.mul_assoc, choose_step]

theorem three : 3 * Layers.layer 21 3 = 21 * total 20 2 := layer_antichains 18 2
theorem four : 4 * Layers.layer 21 4 = 21 * total 20 3 := layer_antichains 17 3
theorem five : 5 * Layers.layer 21 5 = 21 * total 20 4 := layer_antichains 16 4

end T21.Antichains
