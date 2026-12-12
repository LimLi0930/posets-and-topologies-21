import General
import Topology

/-!
# The partition of a finite topology

A setoid on the original labels represents an unlabeled partition exactly
once. Each order on its actual quotient gives one topology. Quotient
classes are never assigned an additional ordering when counting partitions.
-/
namespace T21.Partition

open T21.Pivot T21.General T21.Topology

variable {V : Type}

def blocks (p : Preorder V) : Setoid V where
  r x y := p.le x y ∧ p.le y x
  iseqv := {
    refl := fun x => ⟨p.refl x, p.refl x⟩
    symm := fun h => ⟨h.2, h.1⟩
    trans := fun h k => ⟨p.trans h.1 k.1, p.trans k.2 h.2⟩ }

theorem same_neighborhoods (T : Space V) (x y : V) :
    (blocks (specialization T)).r x y ↔
    ∀ U, T.isOpen U → (U x ↔ U y) :=
  ⟨fun h U o => ⟨h.1 U o, h.2 U o⟩,
   fun h => ⟨fun U o => (h U o).mp, fun U o => (h U o).mpr⟩⟩

def onBlocks (p : Preorder V) : Poset (Quotient (blocks p)) where
  le := Quotient.lift₂ (s₁ := blocks p) (s₂ := blocks p) p.le (by
    intro a b c d ac bd
    change p.le a c ∧ p.le c a at ac
    change p.le b d ∧ p.le d b at bd
    exact propext ⟨fun h => p.trans ac.2 (p.trans h bd.1),
                   fun h => p.trans ac.1 (p.trans h bd.2)⟩)
  refl x := by
    induction x using Quotient.ind
    exact p.refl _
  antisymm x y := by
    induction x, y using Quotient.inductionOn₂
    exact fun h k => Quotient.sound ⟨h,k⟩
  trans x y z := by
    induction x, y, z using Quotient.inductionOn₃
    exact fun h k => p.trans h k

abbrev Decomposition (V : Type) := Σ s : Setoid V, Poset (Quotient s)

def pull (d : Decomposition V) : Preorder V where
  le x y := d.2.le (Quotient.mk d.1 x) (Quotient.mk d.1 y)
  refl _ := d.2.refl _
  trans := d.2.trans _ _ _

theorem recover_blocks (s : Setoid V) (p : Poset (Quotient s)) :
    blocks (pull ⟨s,p⟩) = s := by
  have ext (a b : Setoid V) (e : a.r = b.r) : a = b := by
    cases a; cases b; cases e; rfl
  apply ext
  funext x y
  apply propext
  change (p.le (Quotient.mk s x) (Quotient.mk s y) ∧
    p.le (Quotient.mk s y) (Quotient.mk s x)) ↔ s.r x y
  constructor
  · exact fun h => Quotient.exact (p.antisymm _ _ h.1 h.2)
  · intro h
    have e : Quotient.mk s x = Quotient.mk s y := Quotient.sound h
    rw [e]
    exact ⟨p.refl _,p.refl _⟩

theorem pull_injective (a b : Decomposition V) (h : pull a = pull b) : a = b := by
  obtain ⟨s,p⟩ := a
  obtain ⟨t,q⟩ := b
  have eq : s = t := (recover_blocks s p).symm.trans
    ((congrArg blocks h).trans (recover_blocks t q))
  subst t
  have er : p.le = q.le := by
    funext x y
    induction x, y using Quotient.inductionOn₂ with
    | _ a b => exact congrArg (fun r => r.le a b) h
  have ep : p = q := by cases p; cases q; cases er; rfl
  rw [ep]

def preorderBijection (V : Type) : Bijection (Preorder V) (Decomposition V) where
  toFun p := ⟨blocks p, onBlocks p⟩
  invFun := pull
  left_inv _ := Preorder.same rfl
  right_inv _ := pull_injective _ _ (Preorder.same rfl)

def topologyBijection (V : Type) (xs : List V) (cover : ∀ x, x ∈ xs) :
    Bijection (Space V) (Decomposition V) :=
  let f := finiteBijection V xs cover
  let g := preorderBijection V
  { toFun := fun t => g.toFun (f.toFun t)
    invFun := fun d => f.invFun (g.invFun d)
    left_inv := fun t => by rw [g.left_inv, f.left_inv]
    right_inv := fun d => by rw [f.right_inv, g.right_inv] }

/-- A collection whose elements can be distinguished by finitely many
yes/no tests admits a finite enumeration. -/
private theorem tests {A I : Type} (p : A → I → Prop) (l : List I) (ok : A → Prop)
    (sep : ∀ x y, ok x → ok y → (∀ i ∈ l, p x i ↔ p y i) → x = y) :
    ∃ xs : List A, ∀ x, ok x → x ∈ xs := by
  induction l generalizing ok with
  | nil =>
    by_cases h : ∃ x, ok x
    · obtain ⟨x,hx⟩ := h
      exact ⟨[x], fun y hy => List.mem_singleton.mpr (sep y x hy hx (by simp))⟩
    · exact ⟨[], fun x hx => False.elim (h ⟨x,hx⟩)⟩
  | cons i l ih =>
    have sub (b : Prop) : ∃ xs : List A, ∀ x, ok x ∧ (p x i ↔ b) → x ∈ xs := by
      apply ih
      intro x y hx hy h
      apply sep x y hx.1 hy.1
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hx.2.trans hy.2.symm
      · exact h j hj
    obtain ⟨s,hs⟩ := sub True
    obtain ⟨t,ht⟩ := sub False
    refine ⟨s ++ t, fun x hx => List.mem_append.mpr ?_⟩
    by_cases b : p x i
    · exact .inl (hs x ⟨hx, iff_true_intro b⟩)
    · exact .inr (ht x ⟨hx, iff_false_intro b⟩)

/-- All partitions of a fixed finite set, counted as equivalence relations. -/
theorem finite_partitions (xs : List V) (cover : ∀ x, x ∈ xs) :
    Nonempty (Enumeration (Setoid V)) := by
  let pairs := xs.flatMap fun a => xs.map fun b => (a,b)
  have h (a b : V) : (a,b) ∈ pairs :=
    List.mem_flatMap.mpr ⟨a,cover a,List.mem_map.mpr ⟨b,cover b,rfl⟩⟩
  obtain ⟨t,ht⟩ := tests (fun (s : Setoid V) (a : V × V) => s.r a.1 a.2)
    pairs (fun _ => True) (by
      intro x y _ _ e
      have hr : x.r = y.r := funext fun a => funext fun b => propext (e (a,b) (h a b))
      cases x; cases y; cases hr; rfl)
  exact Enumeration.exists_of_list t (fun s => ht s trivial)

theorem cover_quotient (xs : List V) (cover : ∀ x, x ∈ xs) (s : Setoid V) :
    ∀ q, q ∈ xs.map (Quotient.mk s) :=
  Quotient.ind fun a => List.mem_map.mpr ⟨a,cover a,rfl⟩

theorem finite_fiber (xs : List V) (cover : ∀ x, x ∈ xs) (s : Setoid V) :
    Nonempty (Enumeration (Poset (Quotient s))) := by
  obtain ⟨ys⟩ := Enumeration.selections _ (cover_quotient xs cover s)
    (offDiagonal (Quotient s))
  exact ⟨Enumeration.transport (posetSelection _) ys⟩

theorem finite_spaces (xs : List V) (cover : ∀ x, x ∈ xs) :
    Nonempty (Enumeration (Space V)) := by
  obtain ⟨p⟩ := finite_partitions xs cover
  exact ⟨Enumeration.transport (topologyBijection V xs cover)
    (p.sigma (fun s => Classical.choice (finite_fiber xs cover s)))⟩

/-- Count by the axioms for open sets. No moment or graph inputs occur here. -/
noncomputable def topologies (n : Nat) : Nat :=
  (Classical.choice (finite_spaces (List.ofFn fun i : Fin n => i)
     (fun i => List.mem_ofFn.mpr ⟨i,rfl⟩))).items.length

theorem topologies_eq {n : Nat} (e : Enumeration (Space (Fin n))) :
    topologies n = e.items.length := Enumeration.same_size _ _

/-- Each actual partition contributes one full off-diagonal graph on its blocks. -/
theorem sum_over_partitions {n : Nat} (ps : Enumeration (Setoid (Fin n))) :
    topologies n =
      (ps.items.map (fun s => count (offDiagonal (Quotient s)))).sum := by
  let xs := List.ofFn (fun i : Fin n => i)
  have h : ∀ i, i ∈ xs := fun i => List.mem_ofFn.mpr ⟨i,rfl⟩
  let ys := fun s => Classical.choice (Enumeration.selections _ (cover_quotient xs h s)
    (offDiagonal (Quotient s)))
  let orders := fun s => Enumeration.transport (posetSelection (Quotient s)) (ys s)
  let data := ps.sigma orders
  rw [topologies_eq (Enumeration.transport (topologyBijection _ xs h) data)]
  change (data.items.map _).length = _
  rw [List.length_map, Enumeration.sigma_size]
  have e : (fun s => (orders s).items.length) =
      (fun s => count (offDiagonal (Quotient s))) := by
    funext s
    rw [count_eq (ys s)]
    exact List.length_map (posetSelection _).invFun
  rw [e]

end T21.Partition
