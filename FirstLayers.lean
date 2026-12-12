import Subsets
import Layers
import Minima
import Arithmetic

/-! Counts of orders with prescribed minima by the fixed-label bijection. -/
namespace T21.FirstLayers
open T21.Subsets
open T21.General T21.Layers T21.Pivot T21.Grouping
open T21.Minima (ExactMinima Slots MarkedOrder fresh fixedLabels)

variable {V W A B K : Type} {m n k : Nat}

def rev (f : Bijection V W) : Bijection W V :=
  ⟨f.invFun, f.toFun, f.right_inv, f.left_inv⟩

def comp (f : Bijection V W) (g : Bijection W A) : Bijection V A where
  toFun x := g.toFun (f.toFun x)
  invFun y := f.invFun (g.invFun y)
  left_inv x := by rw [g.left_inv, f.left_inv]
  right_inv y := by rw [f.right_inv, g.right_inv]

def lift (f : Bijection V W) {p : V → Prop} {q : W → Prop}
    (h : ∀ x, p x ↔ q (f.toFun x)) : Bijection {x // p x} {y // q y} where
  toFun x := ⟨_, (h x.val).mp x.property⟩
  invFun y := ⟨f.invFun y.val, (h _).mpr (by rw [f.right_inv]; exact y.property)⟩
  left_inv x := Subtype.ext (f.left_inv _)
  right_inv y := Subtype.ext (f.right_inv _)

def optionIso (f : Bijection V W) : Bijection (Option V) (Option W) where
  toFun := Option.map f.toFun
  invFun := Option.map f.invFun
  left_inv x := by cases x <;> simp [f.left_inv]
  right_inv x := by cases x <;> simp [f.right_inv]

def slotsFin (e : Bijection V (Fin n)) (k : Nat) : Bijection (Slots V k) (Fin (n+k)) := by
  induction k with
  | zero => exact e
  | succ k ih => exact comp (optionIso ih) (rev (pivotZero _))

def palette (k : Nat) : Bijection (Slots Unit k) (Fin (k+1)) := by
  have u : Bijection Unit (Fin 1) :=
    ⟨fun _ => 0, fun _ => (), fun _ => rfl, fun i => Fin.ext (by simp)⟩
  rw [Nat.add_comm k 1]
  exact slotsFin u k

noncomputable def enumOfSize (e : Enumeration A) (h : e.items.length = n) :
    Bijection (Fin n) A := by
  subst n
  exact rev (enumFin e)

noncomputable def inside (s : Subset n k) : Bijection (Fin k) {x // s.val x} :=
  enumOfSize (restrict (labels n) s.val) ((restrict_length _ _).trans s.property)

noncomputable def outside (s : Subset n k) (h : m + k = n) :
    Bijection (Fin m) {x // ¬ s.val x} := by
  apply enumOfSize (restrict (labels n) (fun x => ¬ s.val x))
  rw [restrict_length]
  have hs := split_length (labels n).items s.val
  rw [labels_length, ← size, s.property] at hs
  omega

noncomputable def split (p : V → Prop) (l : Bijection A {x // ¬ p x})
    (r : Bijection B {x // p x}) : Bijection (Sum A B) V := by
  classical
  exact {
    toFun := Sum.elim (fun a => (l.toFun a).val) (fun b => (r.toFun b).val)
    invFun := fun x => if h : p x then .inr (r.invFun ⟨x,h⟩) else .inl (l.invFun ⟨x,h⟩)
    left_inv := by
      intro x
      cases x with
      | inl a => simp [Sum.elim, (l.toFun a).property, l.left_inv]
      | inr b => simp [Sum.elim, (r.toFun b).property, r.left_inv]
    right_inv := by
      intro x
      by_cases h : p x <;> simp [h, Sum.elim, l.right_inv, r.right_inv] }

abbrev Fixed (p : V → Prop) := {P : Poset V // Minimal P = p}

abbrev StrictFixed (p : V → Prop) :=
  {R : Strict V // ∀ x, p x ↔ ∀ y, ¬ R.lt y x}

def fixedStrict (p : V → Prop) : Bijection (Fixed p) (StrictFixed p) := by
  apply lift (posetStrict V)
  intro P
  change Minimal P = p ↔ ∀ x, p x ↔ ∀ y, ¬(P.le y x ∧ y ≠ x)
  have a (x : V) : Minimal P x ↔ ∀ y, ¬(P.le y x ∧ y ≠ x) :=
    ⟨fun h y u => u.2 (h y u.1), fun h y u => Classical.byContradiction
      (fun ne => h y ⟨u, ne⟩)⟩
  exact ⟨fun h x => h ▸ a x, fun h => funext fun x => propext ((a x).trans (h x).symm)⟩

def moveFixed (p : V → Prop) (f : Bijection W V) :
    Bijection (StrictFixed p) (StrictFixed (p ∘ f.toFun)) := by
  apply lift (renameStrict (rev f))
  intro R
  change (∀ x, p x ↔ ∀ y, ¬ R.lt y x) ↔
      ∀ x, p (f.toFun x) ↔ ∀ y, ¬ R.lt (f.toFun y) (f.toFun x)
  constructor
  · intro h x
    rw [h]
    refine ⟨fun u y => u _, ?_⟩
    intro u y
    have v := u (f.invFun y)
    rwa [f.right_inv] at v
  · intro h x
    have h' := h (f.invFun x)
    rw [f.right_inv] at h'
    rw [h']
    refine ⟨?_, fun u y => u _⟩
    intro u y
    have v := u (f.invFun y)
    rwa [f.right_inv] at v

def asExact (q : Sum V K → Prop) (left : ∀ v, ¬ q (.inl v))
    (right : ∀ k, q (.inr k)) : Bijection (StrictFixed q) (ExactMinima V K) where
  toFun P := {
    lt := P.val.lt
    irr := P.val.irrefl
    trans := P.val.trans _ _ _
    minimal k := (P.property _).mp (right k)
    other v := Classical.byContradiction fun h => left v ((P.property _).mpr
      fun x e => h ⟨x, e⟩) }
  invFun P := ⟨⟨P.lt, P.irr, fun _ _ _ => P.trans⟩, by
    intro x
    cases x with
    | inl v =>
      obtain ⟨y, h⟩ := P.other v
      exact iff_of_false (left v) (fun g => g y h)
    | inr k => exact iff_of_true (right k) (P.minimal k)⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Target (m k : Nat) := MarkedOrder (Slots (Fin m) k) (fresh (Fin m) k)

/-- For any prescribed (k+1)-element subset of n = m+k+1 labels, the
remaining m labels supply the point type for the colored bijection. -/
noncomputable def fixed (s : Subset n (k+1)) (h : m + (k+1) = n) :
    Bijection (Fixed s.val) (Target m k) := by
  let l := outside s h
  let r := comp (palette k) (inside s)
  let f := split s.val l r
  let g := fixedLabels (Fin m) (labels m).items (labels m).all k
  exact comp (fixedStrict _) (comp (moveFixed s.val f)
    (comp (asExact _ (fun v => (l.toFun v).property) (fun i => (r.toFun i).property))
      ⟨g.toFun, g.invFun, g.leftInv, g.rightInv⟩))

abbrev Layer (n k : Nat) := {P : Poset (Fin n) // size (Minimal P) = k}

def byMinima (n k : Nat) : Bijection (Layer n k) ((s : Subset n k) × Fixed s.val) where
  toFun p := ⟨⟨Minimal p.val, p.property⟩, ⟨p.val, rfl⟩⟩
  invFun a := ⟨a.snd.val, by rw [a.snd.property, a.fst.property]⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨s, hs⟩, ⟨p, e⟩⟩
    change Minimal p = s at e
    subst s
    rfl

noncomputable def layerEnum (n k : Nat) : Enumeration (Layer n k) :=
  restrict (Classical.choice (poset_finite n)) fun p => size (Minimal p) = k

theorem layer_size (n k : Nat) : layer n k = (layerEnum n k).items.length := by
  rw [layerEnum, restrict_length]
  unfold layer
  congr 1
  unfold Subsets.select
  apply List.filter_congr
  intro p _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rfl

theorem uniform_sum {F : V → Type} (xs : Enumeration V) (f : ∀ v, Bijection (F v) W)
    (ys : Enumeration W) (e : Bijection A (Sigma F)) (z : Enumeration A) :
    z.items.length = xs.items.length * ys.items.length := by
  let fibers : ∀ v, Enumeration (F v) := fun v => Enumeration.transport (f v) ys
  rw [Enumeration.same_size z (Enumeration.transport e (Enumeration.sigma xs fibers))]
  change (List.map _ _).length = _
  rw [List.length_map, Enumeration.sigma_size]
  have ef : (fun v => (fibers v).items.length) = Function.const V ys.items.length :=
    funext fun _ => List.length_map _
  rw [ef, List.map_const, List.sum_replicate_nat]

/-- Summing the fixed-label bijections over all choices of the minimum set. -/
theorem layer_formula (h : m + (k+1) = n) (ys : Enumeration (Target m k)) :
    layer n (k+1) = choose n (k+1) * ys.items.length := by
  rw [layer_size, ← subsets_length]
  exact uniform_sum (subsets n (k+1)) (fun s => fixed s h) ys (byMinima n (k+1)) _

def forget (M : V → Prop) (h : ∀ x y, M x → M y → x = y) :
    Bijection (MarkedOrder V M) (Strict V) where
  toFun p := ⟨p.lt, p.irr, fun _ _ _ => p.trans⟩
  invFun p := ⟨p.lt, p.irrefl, fun {_ _ _} => p.trans _ _ _, by
    intro x y hx hy
    rw [h x y hx hy]
    exact p.irrefl y⟩
  left_inv _ := rfl
  right_inv _ := rfl

def identityIso (V : Type) : Bijection V V := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

theorem small_layer (m k : Nat)
    (h : ∀ x y, fresh (Fin m) k x → fresh (Fin m) k y → x = y) :
    layer (m+k+1) (k+1) = choose (m+k+1) (k+1) * posets (m+k) := by
  let f := comp (forget _ h)
    (comp (renameStrict (slotsFin (identityIso (Fin m)) k)) (rev (posetStrict _)))
  let e := Classical.choice (poset_finite (m+k))
  rw [layer_formula (Nat.add_assoc m k 1).symm (Enumeration.transport f e)]
  exact congrArg (_ * ·) (List.length_map _)

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have z : choose n 0 = 1 := by cases n <;> rfl
    rw [choose, ih, z]

theorem layer_one (m : Nat) : layer (m+1) 1 = (m+1) * posets m := by
  have h := small_layer m 0 (by intro x y hx; exact False.elim hx)
  rw [choose_one] at h
  exact h

theorem layer_two (m : Nat) : layer (m+2) 2 = choose (m+2) 2 * posets (m+1) := by
  apply small_layer m 1
  intro x y hx hy
  change Option (Fin m) at x y
  cases x <;> cases y
  · rfl
  · exact False.elim hy
  · exact False.elim hx
  · exact False.elim hx

theorem one : layer 21 1 = 21 * posets 20 := layer_one 20

theorem two : layer 21 2 = Arithmetic.binom 21 2 * posets 20 := by
  rw [layer_two 19]
  exact congrArg (· * posets 20) (show choose 21 2 = Arithmetic.binom 21 2 by decide)

end T21.FirstLayers
