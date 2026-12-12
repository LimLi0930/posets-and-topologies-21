import Pivot

/-!
# Finite topologies and preorders

Subsets of V are predicates on V. The specialization convention is that
every open neighborhood of x contains every y above x. Finiteness is used
only to show that arbitrary intersections of open sets are open.
-/
namespace T21.Topology

variable {V : Type}

structure Space (V : Type) where
  isOpen : (V → Prop) → Prop
  empty : isOpen (fun _ => False)
  full : isOpen (fun _ => True)
  inter : ∀ U W, isOpen U → isOpen W → isOpen (fun x => U x ∧ W x)
  union : ∀ F : (V → Prop) → Prop, (∀ U, F U → isOpen U) →
    isOpen (fun x => ∃ U, F U ∧ U x)

structure Preorder (V : Type) where
  le : V → V → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z

theorem Preorder.same {P Q : Preorder V} (h : P.le = Q.le) : P = Q := by
  cases P; cases Q; cases h; rfl

theorem Space.same {T S : Space V} (h : T.isOpen = S.isOpen) : T = S := by
  cases T; cases S; cases h; rfl

def specialization (T : Space V) : Preorder V where
  le x y := ∀ U, T.isOpen U → U x → U y
  refl _ _ _ h := h
  trans h k U o p := k U o (h U o p)

def upperTopology (P : Preorder V) : Space V where
  isOpen U := ∀ x y, P.le x y → U x → U y
  empty _ _ _ h := h
  full _ _ _ _ := trivial
  inter _ _ h k x y p q := ⟨h x y p q.1, k x y p q.2⟩
  union _ h x y p q := by
    obtain ⟨U, u, v⟩ := q
    exact ⟨U, u, h U u x y p v⟩

/-- The principal upper set of x tests whether y lies above x. -/
theorem specialization_upperTopology (P : Preorder V) :
    specialization (upperTopology P) = P := by
  have eq : (specialization (upperTopology P)).le = P.le := by
    funext x y
    apply propext
    constructor
    · intro h
      exact h (P.le x) (fun _ _ p q => P.trans q p) (P.refl x)
    · exact fun p U o => o x y p
  exact Preorder.same eq

/-- For each label outside the intersection, one open set suffices to
exclude it. Intersecting these finitely many witnesses gives the result. -/
theorem open_intersections (T : Space V) (xs : List V) (cover : ∀ x, x ∈ xs)
    (F : (V → Prop) → Prop) (hF : ∀ U, F U → T.isOpen U) :
    T.isOpen (fun x => ∀ U, F U → U x) := by
  classical
  let I := fun x => ∀ U, F U → U x
  have approx (ys : List V) : ∃ W, T.isOpen W ∧
      (∀ x, I x → W x) ∧ (∀ x, x ∈ ys → W x → I x) := by
    induction ys with
    | nil => exact ⟨_, T.full, fun _ _ => trivial, by simp⟩
    | cons x ys ih =>
      obtain ⟨W, o, lower, upper⟩ := ih
      by_cases e : ∃ U, F U ∧ ¬ U x
      · obtain ⟨U, u, h⟩ := e
        refine ⟨_, T.inter W U o (hF U u), fun z p => ⟨lower z p, p U u⟩, ?_⟩
        intro z m q
        rcases List.mem_cons.mp m with rfl | m
        · exact False.elim (h q.2)
        · exact upper z m q.1
      · refine ⟨W, o, lower, ?_⟩
        intro z m q
        rcases List.mem_cons.mp m with rfl | m
        · exact fun U u => Classical.byContradiction fun n => e ⟨U, u, n⟩
        · exact upper z m q
  obtain ⟨W, o, lower, upper⟩ := approx xs
  have eq : I = W := funext fun x => propext ⟨lower x, upper x (cover x)⟩
  change T.isOpen I
  rw [eq]
  exact o

theorem upperTopology_specialization (T : Space V)
    (xs : List V) (cover : ∀ x, x ∈ xs) : upperTopology (specialization T) = T := by
  have principal (x : V) : T.isOpen ((specialization T).le x) := by
    have o := open_intersections T xs cover (fun U => T.isOpen U ∧ U x) (fun _ h => h.1)
    have eq : (specialization T).le x = (fun y => ∀ U, T.isOpen U ∧ U x → U y) :=
      funext fun _ => propext ⟨fun h U u => h U u.1 u.2, fun h U o p => h U ⟨o,p⟩⟩
    rw [eq]
    exact o
  have eq : (upperTopology (specialization T)).isOpen = T.isOpen := by
    funext U
    apply propext
    constructor
    · intro up
      let F := fun W => ∃ x, U x ∧ W = (specialization T).le x
      have o : ∀ W, F W → T.isOpen W := by
        rintro _ ⟨x, _, rfl⟩
        exact principal x
      have e : U = (fun y => ∃ W, F W ∧ W y) := by
        funext y
        apply propext
        constructor
        · exact fun p => ⟨_, ⟨y, p, rfl⟩, (specialization T).refl y⟩
        · rintro ⟨_, ⟨x, u, rfl⟩, q⟩
          exact up x y q u
      exact e.symm ▸ T.union F o
    · exact fun o _ _ p => p U o
  exact Space.same eq

/-- The list may have repetitions and may be empty. -/
def finiteBijection (V : Type) (xs : List V) (cover : ∀ x, x ∈ xs) :
    T21.Pivot.Bijection (Space V) (Preorder V) :=
  ⟨specialization, upperTopology, fun T => upperTopology_specialization T xs cover,
   specialization_upperTopology⟩

/-- Two points with exactly the same open neighborhoods coincide in a T₀ space. -/
def T0 (T : Space V) : Prop :=
  ∀ x y, (∀ U, T.isOpen U → (U x ↔ U y)) → x = y

def Antisymmetric (P : Preorder V) : Prop :=
  ∀ x y, P.le x y → P.le y x → x = y

theorem t0_iff_antisymmetric (T : Space V) : T0 T ↔ Antisymmetric (specialization T) :=
  ⟨fun h x y p q => h x y fun U o => ⟨p U o, q U o⟩,
   fun h x y k => h x y (fun U o => (k U o).mp) (fun U o => (k U o).mpr)⟩

end T21.Topology
