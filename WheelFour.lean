import WheelTriples
import Anchor

/-!
# Four distinguished labels and a wheel on the remaining vertices

Two of the labels form the distinguished pair. We keep the other two
positions fixed throughout, using the doubled symmetric weight of Anchor.
-/
namespace T21.WheelFour
open T21.Pivot T21.General T21.FirstLayers T21.Colors T21.VerifiedCounts
open scoped Classical

variable {V : Type}

noncomputable def cmp (p : Strict V) (i j : V) : Int :=
  if p.lt i j then 1 else if p.lt j i then -1 else 0

theorem cmp_one (p : Strict V) (i j : V) : cmp p i j = 1 ↔ p.lt i j := by
  unfold cmp
  split <;> simp_all <;> split <;> decide

theorem cmp_zero (p : Strict V) (i j : V) :
    cmp p i j = 0 ↔ ¬p.lt i j ∧ ¬p.lt j i := by
  unfold cmp
  split <;> simp_all

noncomputable def chart (p : Strict V) : Anchor.Chart (Option V) none :=
  ⟨{ s
       | some i, some j => cmp p i j
       | _, _ => 0
     skew := by
       rintro (_|i) (_|j) <;> try rfl
       have a : p.lt i j → ¬p.lt j i := fun e f => p.irrefl _ (p.trans _ _ _ e f)
       unfold cmp
       by_cases b : p.lt i j
       · simp [b, a b]
       by_cases c : p.lt j i <;> simp [b,c]
     upper := by
       rintro (_|i) (_|j) <;> try exact (by decide : (0 : Int) ≤ 1)
       unfold cmp
       by_cases a : p.lt i j <;> by_cases b : p.lt j i <;> simp [a,b]
     transitive := by
       rintro (_|i) (_|j) (_|k) a b <;> try exact False.elim ((by decide : (0 : Int) ≠ 1) a)
       all_goals try exact False.elim ((by decide : (0 : Int) ≠ 1) b)
       exact (cmp_one _ _ _).mpr (p.trans _ _ _ ((cmp_one _ _ _).mp a) ((cmp_one _ _ _).mp b)) },
    fun i => by cases i <;> rfl⟩

noncomputable def fromChart (q : Anchor.Chart (Option V) none) : Strict V where
  lt i j := q.val.s (some i) (some j) = 1
  irrefl i := by rw [Anchor.diagonal]; decide
  trans _ _ _ := q.val.transitive _ _ _

noncomputable def charts (V : Type) :
    Bijection (Strict V) (Anchor.Chart (Option V) none) where
  toFun := chart
  invFun := fromChart
  left_inv p := Strict.ext (cmp_one p)
  right_inv q := by
    apply Subtype.ext
    have ext : ∀ A B : Anchor.Order (Option V), A.s = B.s → A = B := by
      rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ e
      cases e
      rfl
    apply ext
    funext x y
    cases x with
    | none => cases y <;> exact (q.property _).symm
    | some i =>
      cases y with
      | none =>
        have h := q.val.skew (some i) none
        rw [q.property] at h
        exact h.symm
      | some j =>
        have u := q.val.upper (some i) (some j)
        have l := Anchor.lower q.val (some i) (some j)
        have s := q.val.skew (some i) (some j)
        change cmp (fromChart q) i j = _
        unfold cmp fromChart
        simp only
        split
        · omega
        · split <;> omega

theorem cmp_chart (p : Strict V) (i j : V) :
    Anchor.t (chart p).val none (some i) (some j) = cmp p i j :=
  Anchor.original (chart p) _ _

private theorem once {A : Type} [DecidableEq A] (e : Enumeration A) (x : A) :
    e.items.count x = 1 := by
  have h := e.unique
  have a := e.all x
  generalize e.items = ys at h a ⊢
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨n,u⟩ := List.nodup_cons.mp h
    rw [List.count_cons]
    by_cases f : y = x
    · subst y
      simp [List.count_eq_zero_of_not_mem n]
    simp [f, ih u ((List.mem_cons.mp a).resolve_left (Ne.symm f))]

abbrev Ground (m : Nat) := Bool ⊕ Labels (m+2)
variable {m : Nat}
def x : Ground m := .inl false
def y : Ground m := .inl true
def u : Ground m := .inr none
def v : Ground m := .inr (some none)

noncomputable def weight (p : Strict (Ground m)) : Int :=
  Anchor.weight (chart p).val (some x) (some y) none (some u) (some v)

noncomputable def indicator (p : Strict (Ground m)) : Int :=
  Anchor.flat (chart p).val (some x) (some y) none (some u) (some v)

theorem balance (e : Enumeration (Strict (Ground m))) :
    (e.items.map weight).sum = 2 * (e.items.map indicator).sum := by
  let qs := Enumeration.transport (rev (charts _)) e
  have h := Anchor.fixed_pair qs.items (once qs) (some x) (some y) (some u) (some v)
    (by simp) (by simp [x,u]) (by simp [x,v]) (by simp) (by simp [y,u]) (by simp [y,v])
    (by simp) (by simp) (by simp [u,v])
  unfold qs at h
  simp only [Enumeration.transport, List.map_map] at h
  exact h

def four (i : Ground m) : Prop := i = x ∨ i = y ∨ i = u ∨ i = v

theorem indicator_eq (p : Strict (Ground m)) :
    indicator p = if Antichains.anti four p then 1 else 0 := by
  unfold indicator Anchor.flat
  simp only [cmp_chart, cmp_zero]
  have iff :
      ((¬p.lt x y ∧ ¬p.lt y x) ∧ (¬p.lt x u ∧ ¬p.lt u x) ∧
       (¬p.lt x v ∧ ¬p.lt v x) ∧ (¬p.lt y u ∧ ¬p.lt u y) ∧
       (¬p.lt y v ∧ ¬p.lt v y) ∧ (¬p.lt u v ∧ ¬p.lt v u)) ↔ Antichains.anti four p := by
    constructor
    · rintro ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩ i j (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
        first | exact p.irrefl _ | assumption
    · intro h
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> apply h <;> simp [four]
  simp only [iff]


def slots (m : Nat) : Bijection (Ground m) (Minima.Slots (Fin m) 4) where
  toFun
    | .inl false => none
    | .inl true => some none
    | .inr none => some (some none)
    | .inr (some none) => some (some (some none))
    | .inr (some (some i)) => some (some (some (some ((numbering m).toFun i))))
  invFun
    | none => x
    | some none => y
    | some (some none) => u
    | some (some (some none)) => v
    | some (some (some (some i))) => .inr (some (some ((numbering m).invFun i)))
  left_inv := by
    rintro ((_ | _) | (_ | (_ | i))) <;> first | rfl | simp [(numbering m).left_inv]
  right_inv := by
    rintro (_ | (_ | (_ | (_ | i)))) <;> first | rfl | simp [(numbering m).right_inv]

def identify (m : Nat) :
    Bijection (Target m 4) {p : Strict (Ground m) // Antichains.anti four p} := by
  refine comp (Antichains.rename (slots m) (p := four) ?_) (Antichains.asStrict _)
  rintro ((_ | _) | (_ | (_ | i)))
  · exact iff_of_true (Or.inl rfl) trivial
  · exact iff_of_true (Or.inr (Or.inl rfl)) trivial
  · exact iff_of_true (Or.inr (Or.inr (Or.inl rfl))) trivial
  · exact iff_of_true (Or.inr (Or.inr (Or.inr rfl))) trivial
  · exact iff_of_false (by simp [four,x,y,u,v]; intro h; cases h) id

theorem sum_flat (e : Enumeration (Strict (Ground m))) :
    (e.items.map indicator).sum = ((Antichains.prescribed m 4).items.length : Int) := by
  rw [Enumeration.same_size _ (Enumeration.transport (identify m)
    (Subsets.restrict e (Antichains.anti four)))]
  simp only [Enumeration.transport, List.length_map, Subsets.restrict_length]
  generalize e.items = ys
  induction ys with
  | nil => rfl
  | cons p ys ih =>
    rw [List.map_cons, List.sum_cons, ih, indicator_eq]
    by_cases h : Antichains.anti four p <;> simp [Subsets.select, h] <;> omega

def free (p : Strict (Ground m)) := ∀ i j : Bool, ¬p.lt (.inl i) (.inl j)

private theorem filter_weight (e : Enumeration (Strict (Ground m))) :
    (e.items.map weight).sum =
    ((Subsets.restrict e free).items.map (fun p => weight p.val)).sum := by
  rw [show (fun p : {r : Strict (Ground m) // free r} => weight p.val) = weight ∘ Subtype.val from rfl, ← List.map_map]
  rw [Subsets.restrict, List.attachWith_map_subtype_val]
  generalize e.items = ys
  induction ys with
  | nil => rfl
  | cons p ys ih =>
    rw [List.map_cons, List.sum_cons, ih]
    by_cases h : free p
    · simp [Subsets.select,h]
    have ne : cmp p x y ≠ 0 := by
      intro eq
      obtain ⟨a,b⟩ := (cmp_zero p x y).mp eq
      exact h (by rintro (_|_) (_|_) <;> first | exact p.irrefl _ | exact a | exact b)
    have z : weight p = 0 := by simp [weight, Anchor.weight, cmp_chart, ne]
    simp [Subsets.select,h,z]

def score (a b : Color) :=
  if sign a false = sign a true ∧ sign b false = sign b true then
    Anchor.score (sign a false) (sign b false) else 0

def coefficient (c : Labels (m+2) → Color) : Int := score (c none) (c (some none))

theorem cmp_sign (p : Pair V) (b : Bool) (w : V) :
    cmp p.val (.inl b) (.inr w) = sign (coloring p w) b := by
  have t : ∀ a : Color, ∀ i, (if above a i then (1 : Int) else
    if below a i then -1 else 0) = sign a i := by decide
  unfold cmp
  refine Eq.trans ?_ (t (coloring p w) b)
  have h := above_iff p w b
  have l := below_iff p w b
  by_cases a : p.val.lt (.inl b) (.inr w)
  · rw [if_pos a, if_pos (h.mpr a)]
  rw [if_neg a, if_neg (mt h.mp a)]
  by_cases z : p.val.lt (.inr w) (.inl b)
  · rw [if_pos z, if_pos (l.mpr z)]
  rw [if_neg z, if_neg (mt l.mp z)]

theorem weight_eq (p : Pair (Labels (m+2))) :
    weight p.val = coefficient (m := m) (coloring p) := by
  have z := (cmp_zero p.val x y).mpr ⟨p.property _ _, p.property _ _⟩
  simp only [weight, Anchor.weight, cmp_chart, z, true_and]
  simp only [x,y,u,v,cmp_sign,coefficient,score]


open T21.WheelTriples

private theorem perm_sum {A : Type} {l k : List A} (f : A → Int) (h : l.Perm k) :
    (l.map f).sum = (k.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

private theorem sum_append (l k : List Int) : (l ++ k).sum = l.sum + k.sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.cons_append, List.sum_cons, ih, Int.add_assoc]

private theorem weighted {A : Type} {F : A → Type} (cs : Enumeration A)
    (ys : ∀ c, Enumeration (F c)) (w : A → Int) :
    ((cs.sigma ys).items.map (fun z => w z.fst)).sum =
      (cs.items.map (fun c => w c * ((ys c).items.length : Int))).sum := by
  change (((cs.items.flatMap (fun c => (ys c).items.map
    (fun r => (⟨c,r⟩ : Sigma F)))).map _).sum) = _
  induction cs.items with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, List.map_append, sum_append, ih, List.map_cons,
      List.sum_cons, List.map_map]
    congr 1
    change ((ys c).items.map (fun _ => w c)).sum = _
    induction (ys c).items with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons, Int.natCast_succ,
        Int.mul_add, Int.mul_one, Int.add_comm]

def doubled (m : Nat) : Int :=
  ((Wheels.colorings (m+2)).items.map (fun c => coefficient (m := m) c *
    (solve (m+2) (Wheels.graphOf c) : Int))).sum

theorem sum_weight (e : Enumeration (Strict (Ground m))) :
    (e.items.map weight).sum = doubled m := by
  let ps : Enumeration (Pair (Labels (m+2))) := Subsets.restrict e free
  let f := comp (Colors.fixed_pair (Labels (m+2))) (rotateAll _)
  let ys := fun c => selections (points (m+2)) c
  let cs := Wheels.colorings (m+2)
  let zs := Enumeration.transport f (cs.sigma ys)
  have perm : ps.items.Perm zs.items := List.perm_iff_count.mpr (fun t =>
    (once ps t).trans (once zs t).symm)
  rw [filter_weight]
  change (ps.items.map (fun p => weight p.val)).sum = _
  rw [perm_sum (fun p => weight p.val) perm]
  have h (p : Coded (Labels (m+2))) :
      weight (f.invFun p).val = coefficient (m := m) p.fst := by
    rw [weight_eq]
    exact congrArg (coefficient (m := m)) (congrArg Sigma.fst (f.right_inv p))
  change (((cs.sigma ys).items.map f.invFun).map _).sum = _
  rw [List.map_map]
  simp only [Function.comp_def, h]
  rw [weighted cs ys (coefficient (m := m))]
  unfold doubled
  congr 1
  apply List.map_congr_left
  intro c _
  rw [← count_eq (ys c), Wheels.value]

theorem fixed (m : Nat) :
    doubled m = 2 * ((Antichains.prescribed m 4).items.length : Int) := by
  let iso := comp (slots m) (slotsFin (identityIso (Fin m)) 4)
  let e := Enumeration.transport (renameStrict iso) (Marked.orders (m+4))
  rw [← sum_weight e, balance, sum_flat]

def run (m : Nat) := Arithmetic.binom (m+4) 4 * ((doubled m).toNat / 2)

theorem correct (m : Nat) : Antichains.total (m+4) 4 = run m := by
  rw [Antichains.total_formula, Marked.choose_eq_binom, run, fixed]
  have h (a : Nat) : (2 * (a : Int)).toNat / 2 = a := by omega
  rw [h]

theorem layer_five : 5 * Layers.layer 21 5 = 21 * run 16 :=
  Antichains.five.trans (congrArg (21 * ·) (correct 16))

theorem small : Antichains.total 4 4 = 1 := by
  rw [correct 0]
  decide +kernel

end T21.WheelFour
