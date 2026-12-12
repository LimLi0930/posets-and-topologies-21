import Pivot

/-!
# From labeled partial orders to the initial optional graph

The carrier is fixed. Different relations on the same labels are counted
separately. The first deletion makes label zero the pivot and leaves the
other labels in their original order.
-/
namespace T21.General

open T21.Pivot

universe u
variable {V W : Type u}

/-- A partial order in its reflexive convention. -/
structure Poset (V : Type u) where
  le : Rel V
  refl : ∀ x, le x x
  antisymm : ∀ x y, le x y → le y x → x = y
  trans : ∀ x y z, le x y → le y z → le x z

/-- A strict partial order has no diagonal and is transitive. -/
structure Strict (V : Type u) where
  lt : Rel V
  irrefl : ∀ x, ¬lt x x
  trans : ∀ x y z, lt x y → lt y z → lt x z

theorem Poset.ext {p q : Poset V} (h : ∀ x y, p.le x y ↔ q.le x y) : p = q := by
  have e : p.le = q.le := funext fun x => funext fun y => propext (h x y)
  cases p
  cases q
  cases e
  rfl

theorem Strict.ext {p q : Strict V} (h : ∀ x y, p.lt x y ↔ q.lt x y) : p = q := by
  have e : p.lt = q.lt := funext fun x => funext fun y => propext (h x y)
  cases p
  cases q
  cases e
  rfl

def strictPart (p : Poset V) : Strict V where
  lt x y := p.le x y ∧ x ≠ y
  irrefl _ h := h.2 rfl
  trans x y z h k := by
    refine ⟨p.trans x y z h.1 k.1, ?_⟩
    intro e
    subst z
    exact h.2 (p.antisymm x y h.1 k.1)

def reflexiveClosure (p : Strict V) : Poset V where
  le x y := x = y ∨ p.lt x y
  refl _ := .inl rfl
  antisymm x y h k := by
    rcases h with e | h
    · exact e
    rcases k with e | k
    · exact e.symm
    exact False.elim (p.irrefl x (p.trans x y x h k))
  trans x y z h k := by
    rcases h with rfl | h
    · exact k
    rcases k with rfl | k
    · exact .inr h
    exact .inr (p.trans _ _ _ h k)

def posetStrict (V : Type u) : Bijection (Poset V) (Strict V) where
  toFun := strictPart
  invFun := reflexiveClosure
  left_inv := by
    intro p
    apply Poset.ext
    intro x y
    change (x = y ∨ p.le x y ∧ x ≠ y) ↔ p.le x y
    by_cases h : x = y
    · subst y
      simp [p.refl]
    · simp [h]
  right_inv := by
    intro p
    apply Strict.ext
    intro x y
    change ((x = y ∨ p.lt x y) ∧ x ≠ y) ↔ p.lt x y
    refine ⟨fun h => h.1.resolve_left h.2, fun h => ⟨.inr h, ?_⟩⟩
    intro e
    subst y
    exact p.irrefl x h

def offDiagonal (V : Type u) : Rel V := fun x y => x ≠ y

/-- In the complete graph the only obstruction to applying local closure
would be an opposite pair, which the selection axioms already forbid. -/
def strictSelection (V : Type u) :
    Bijection (Strict V) (Selection (offDiagonal V)) where
  toFun p := ⟨p.lt, by
    constructor
    · intro x y h e
      subst y
      exact p.irrefl x h
    · exact fun x y h k => p.irrefl x (p.trans x y x h k)
    · exact fun x y z h k _ => p.trans x y z h k⟩
  invFun t := {
    lt := t.val
    irrefl := fun x h => t.property.asymm x x h h
    trans := by
      intro x y z h k
      apply t.property.close x y z h k
      intro e
      subst z
      exact t.property.asymm x y h k }
  left_inv _ := rfl
  right_inv _ := rfl

private def compose {A B C : Type u} (f : Bijection A B) (g : Bijection B C) :
    Bijection A C where
  toFun a := g.toFun (f.toFun a)
  invFun c := f.invFun (g.invFun c)
  left_inv a := by rw [g.left_inv, f.left_inv]
  right_inv c := by rw [f.right_inv, g.right_inv]

def posetSelection (V : Type u) :
    Bijection (Poset V) (Selection (offDiagonal V)) :=
  compose (posetStrict V) (strictSelection V)

/-- A complete, duplicate-free enumeration of ordinary labeled partial orders. -/
theorem poset_finite (n : Nat) : Nonempty (Enumeration (Poset (Fin n))) := by
  let labels := List.ofFn (fun i : Fin n => i)
  have cover : ∀ i, i ∈ labels := fun i => List.mem_ofFn.mpr ⟨i, rfl⟩
  obtain ⟨e⟩ := Enumeration.selections labels cover (offDiagonal (Fin n))
  exact ⟨Enumeration.transport (posetSelection _) e⟩

noncomputable def posets (n : Nat) : Nat :=
  (Classical.choice (poset_finite n)).items.length

theorem posets_eq {n : Nat} (e : Enumeration (Poset (Fin n))) :
    posets n = e.items.length := Enumeration.same_size _ _

/-- Any bijection to the selections of a graph identifies the corresponding counts. -/
theorem via_graph {n : Nat} {A : Type} {R : Rel A}
    (f : Bijection (Poset (Fin n)) (Selection R)) : posets n = count R := by
  let g : Bijection (Selection R) (Poset (Fin n)) :=
    ⟨f.invFun, f.toFun, f.right_inv, f.left_inv⟩
  obtain ⟨e⟩ := poset_finite n
  rw [posets_eq e, count_eq (Enumeration.transport g e)]
  exact (List.length_map f.toFun).symm

theorem posets_count (n : Nat) : posets n = count (offDiagonal (Fin n)) :=
  via_graph (posetSelection _)

theorem posets_zero : posets 0 = 1 := by
  have e : offDiagonal (Fin 0) = fun _ _ => False := by
    funext i
    exact Fin.elim0 i
  rw [posets_count, e, base_count]

def relabel (f : V → W) (p : Strict W) : Strict V where
  lt i j := p.lt (f i) (f j)
  irrefl i := p.irrefl (f i)
  trans i j k := p.trans (f i) (f j) (f k)

def renameStrict (f : Bijection V W) : Bijection (Strict V) (Strict W) where
  toFun := relabel f.invFun
  invFun := relabel f.toFun
  left_inv p := by
    apply Strict.ext
    intro i j
    simp [relabel, f.left_inv]
  right_inv p := by
    apply Strict.ext
    intro i j
    simp [relabel, f.right_inv]

/-- Count strict orders on any labeled carrier, including a set of quotient classes. -/
theorem posets_eq_strict {n : Nat} {A : Type} (f : Bijection A (Fin n))
    (e : Enumeration (Strict A)) : posets n = e.items.length := by
  let g : Bijection (Fin n) A := ⟨f.invFun, f.toFun, f.right_inv, f.left_inv⟩
  let h := compose (posetStrict (Fin n)) (renameStrict g)
  rw [posets_eq (Enumeration.transport h e)]
  exact List.length_map h.invFun

theorem posets_count_on {n : Nat} {A : Type} (f : Bijection A (Fin n)) :
    posets n = count (offDiagonal A) := by
  let g : Bijection (Fin n) A := ⟨f.invFun, f.toFun, f.right_inv, f.left_inv⟩
  exact via_graph (compose (posetStrict (Fin n))
    (compose (renameStrict g) (strictSelection A)))

def pivotZero (n : Nat) : Bijection (Fin (n+1)) (Option (Fin n)) where
  toFun := Fin.cases (motive := fun _ => Option (Fin n)) none some
  invFun := fun x => x.elim 0 Fin.succ
  left_inv i := by
    induction i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  right_inv x := by cases x <;> rfl

def unrestricted (V : Type u) : Interval V where
  S _ _ := True
  F _ _ := False
  refl _ := trivial
  trans _ _ _ _ _ := trivial
  sub _ _ _ := trivial
  irrel _ := id
  absorbL _ _ _ _ := id
  absorbR _ _ _ h _ := h

theorem unrestricted_optional (V : Type u) :
    (unrestricted V).optional = offDiagonal V := by
  funext i j
  simp [Interval.optional, unrestricted, offDiagonal]

theorem first_deletion (n : Nat) :
    ∃ branches : Enumeration (Branch (offDiagonal (Option (Fin n)))),
    posets (n+1) = (branches.items.map
      (fun q => count (remaining (offDiagonal (Option (Fin n))) q))).sum := by
  let f := pivotZero n
  let g : Bijection (Option (Fin n)) (Fin (n+1)) :=
    ⟨f.invFun, f.toFun, f.right_inv, f.left_inv⟩
  have h := finite_deletion n (unrestricted _)
  rw [unrestricted_optional] at h
  rw [posets_count_on g]
  exact h

end T21.General
