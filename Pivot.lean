import Init

/-!
# Vertex deletion for intervals of relations

The labels have type `Option V` and the pivot is `none`. No finiteness is
needed for the structural statement. The counting recurrence is realized
by two mutually inverse maps onto a dependent sum indexed by the choices
of optional neighbors. The child graph in that sum is defined directly
by the three rectangles in intervals.md, with no dependence on the forced
relation or on the sequence of earlier deletions.
-/

namespace T21.Pivot

universe u
variable {V : Type u}

abbrev Rel (V : Type u) := V → V → Prop

/-- A map equipped with a two-sided inverse. -/
structure Bijection (A B : Type u) where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- The two local constraints on a subset of the optional arcs. -/
structure Valid (R T : Rel V) : Prop where
  sub : ∀ i j, T i j → R i j
  asymm : ∀ i j, T i j → T j i → False
  close : ∀ i j k, T i j → T j k → R i k → T i k

def Selection (R : Rel V) := {t : Rel V // Valid R t}

/-- S is a preorder. As S is reflexive, the left and right absorption laws
together are equivalent to S F S ⊆ F. They also imply transitivity of F. -/
structure Interval (V : Type u) where
  S : Rel V
  F : Rel V
  refl : ∀ i, S i i
  trans : ∀ i j k, S i j → S j k → S i k
  sub : ∀ i j, F i j → S i j
  irrel : ∀ i, F i i → False
  absorbL : ∀ i j k, S i j → F j k → F i k
  absorbR : ∀ i j k, F i j → S j k → F i k

def Interval.optional (b : Interval V) : Rel V :=
  fun i j => b.S i j ∧ ¬b.F i j ∧ i ≠ j

structure Order (b : Interval V) where
  edge : Rel V
  contains : ∀ i j, b.F i j → edge i j
  allowed : ∀ i j, edge i j → b.S i j
  irrefl : ∀ i, edge i i → False
  trans : ∀ i j k, edge i j → edge j k → edge i k

theorem Order.ext {b : Interval V} {p q : Order b}
    (h : ∀ i j, p.edge i j ↔ q.edge i j) : p = q := by
  have he : p.edge = q.edge := funext fun i => funext fun j => propext (h i j)
  cases p
  cases q
  cases he
  rfl

def select {b : Interval V} {R : Rel V} (h : b.optional = R)
    (p : Order b) : Selection R :=
  ⟨fun i j => p.edge i j ∧ ¬b.F i j, by
    subst R
    constructor
    · intro i j hij
      refine ⟨p.allowed i j hij.1, hij.2, ?_⟩
      intro e
      subst j
      exact p.irrefl i hij.1
    · intro i j hij hji
      exact p.irrefl i (p.trans i j i hij.1 hji.1)
    · intro i j k hij hjk hik
      exact ⟨p.trans i j k hij.1 hjk.1, hik.2.1⟩⟩

def complete {b : Interval V} {R : Rel V} (h : b.optional = R)
    (t : Selection R) : Order b where
  edge i j := b.F i j ∨ t.val i j
  contains _ _ := Or.inl
  allowed := by
    subst R
    intro i j hij
    exact hij.elim (b.sub i j) (fun e => (t.property.sub i j e).1)
  irrefl := by
    intro i hii
    exact hii.elim (b.irrel i) (fun e => t.property.asymm i i e e)
  trans := by
    subst R
    intro i j k hij hjk
    rcases hij with fij | tij
    · have sjk := hjk.elim (b.sub j k) (fun e => (t.property.sub j k e).1)
      exact Or.inl (b.absorbR i j k fij sjk)
    · have sij := (t.property.sub i j tij).1
      rcases hjk with fjk | tjk
      · exact Or.inl (b.absorbL i j k sij fjk)
      · by_cases f : b.F i k
        · exact Or.inl f
        · have sik := b.trans i j k sij (t.property.sub j k tjk).1
          refine Or.inr (t.property.close i j k tij tjk ⟨sik, f, ?_⟩)
          intro e
          subst k
          exact t.property.asymm i j tij tjk

theorem complete_select {b : Interval V} {R : Rel V} (h : b.optional = R)
    (p : Order b) : complete h (select h p) = p := by
  apply Order.ext
  intro i j
  change b.F i j ∨ (p.edge i j ∧ ¬b.F i j) ↔ p.edge i j
  constructor
  · intro e
    exact e.elim (p.contains i j) And.left
  · intro e
    by_cases f : b.F i j
    · exact Or.inl f
    · exact Or.inr ⟨e,f⟩

theorem select_complete {b : Interval V} {R : Rel V} (h : b.optional = R)
    (t : Selection R) : select h (complete h t) = t := by
  subst R
  apply Subtype.ext
  funext i j
  apply propext
  change (b.F i j ∨ t.val i j) ∧ ¬b.F i j ↔ t.val i j
  constructor
  · intro e
    exact e.1.resolve_left e.2
  · intro e
    exact ⟨Or.inr e, (t.property.sub i j e).2.1⟩

def orderSelection (b : Interval V) : Bijection (Order b) (Selection b.optional) where
  toFun := select rfl
  invFun := complete rfl
  left_inv := complete_select rfl
  right_inv := select_complete rfl

/-- The branch index: D ⊆ I, U ⊆ O, D ∩ U = ∅. -/
structure Branch (R : Rel (Option V)) where
  D : V → Prop
  U : V → Prop
  incoming : ∀ i, D i → R (some i) none
  outgoing : ∀ i, U i → R none (some i)
  separate : ∀ i, D i → U i → False

theorem Branch.ext {R : Rel (Option V)} {a b : Branch R}
    (hd : ∀ i, a.D i ↔ b.D i) (hu : ∀ i, a.U i ↔ b.U i) : a = b := by
  have e : a.D = b.D := funext fun i => propext (hd i)
  have f : a.U = b.U := funext fun i => propext (hu i)
  cases a
  cases b
  cases e
  cases f
  rfl

/-- Delete the pivot and the three rectangles in intervals.md. -/
def remaining (R : Rel (Option V)) (q : Branch R) : Rel V :=
  fun i j =>
    R (some i) (some j) ∧
    ¬(q.D i ∧ q.U j) ∧
    ¬((R (some i) none ∧ ¬q.D i) ∧ q.D j) ∧
    ¬(q.U i ∧ R none (some j) ∧ ¬q.U j)

variable {b : Interval (Option V)}

def lower (q : Branch b.optional) (i : V) : Prop := b.F (some i) none ∨ q.D i
def upper (q : Branch b.optional) (i : V) : Prop := b.F none (some i) ∨ q.U i

theorem lower_ok (q : Branch b.optional) (i : V) (h : lower q i) :
    b.S (some i) none :=
  h.elim (b.sub _ _) (fun e => (q.incoming i e).1)

theorem upper_ok (q : Branch b.optional) (i : V) (h : upper q i) :
    b.S none (some i) :=
  h.elim (b.sub _ _) (fun e => (q.outgoing i e).1)

theorem disjoint (q : Branch b.optional) (i : V) (h : lower q i)
    (g : upper q i) : False := by
  have l := lower_ok q i h
  have u := upper_ok q i g
  rcases h with f | d
  · exact b.irrel none (b.absorbL _ _ _ u f)
  rcases g with f | a
  · exact b.irrel none (b.absorbR _ _ _ f l)
  exact q.separate i d a

/-- The residual interval on the labels that remain. -/
def child (q : Branch b.optional) : Interval V where
  S i j := b.S (some i) (some j) ∧ (lower q j → lower q i) ∧ (upper q i → upper q j)
  F i j := b.F (some i) (some j) ∨ (lower q i ∧ upper q j)
  refl i := ⟨b.refl _, id, id⟩
  trans i j k x y :=
    ⟨b.trans _ _ _ x.1 y.1, fun t => x.2.1 (y.2.1 t), fun t => y.2.2 (x.2.2 t)⟩
  sub := by
    intro i j e
    rcases e with f | ⟨d,u⟩
    · exact ⟨b.sub _ _ f, fun l => Or.inl (b.absorbR _ _ _ f (lower_ok q j l)),
        fun h => Or.inl (b.absorbL _ _ _ (upper_ok q i h) f)⟩
    · exact ⟨b.trans _ _ _ (lower_ok q i d) (upper_ok q j u), fun _ => d, fun _ => u⟩
  irrel i e := e.elim (b.irrel _) (fun p => disjoint q i p.1 p.2)
  absorbL := by
    intro i j k x y
    exact y.elim (fun f => Or.inl (b.absorbL _ _ _ x.1 f))
      (fun p => Or.inr ⟨x.2.1 p.1, p.2⟩)
  absorbR := by
    intro i j k x y
    exact x.elim (fun f => Or.inl (b.absorbR _ _ _ f y.1))
      (fun p => Or.inr ⟨p.1, y.2.2 p.2⟩)

theorem child_optional (q : Branch b.optional) :
    (child q).optional = remaining b.optional q := by
  funext i j
  apply propext
  constructor
  · intro e
    rcases e with ⟨⟨s,lo,hi⟩,nf,ne⟩
    refine ⟨⟨s, fun f => nf (Or.inl f), fun eq => ne (Option.some.inj eq)⟩, ?_, ?_, ?_⟩
    · intro h
      exact nf (Or.inr ⟨Or.inr h.1, Or.inr h.2⟩)
    · intro h
      exact (lo (Or.inr h.2)).elim h.1.1.2.1 h.1.2
    · intro h
      exact (hi (Or.inr h.1)).elim h.2.1.2.1 h.2.2
  · intro h
    rcases h with ⟨⟨s,nf,ne⟩,a,c,d⟩
    refine ⟨⟨s, ?_, ?_⟩, ?_, fun eq => ne (congrArg some eq)⟩
    · intro lo
      rcases lo with f | dj
      · exact Or.inl (b.absorbL _ _ _ s f)
      · by_cases f : b.F (some i) none
        · exact Or.inl f
        have si := b.trans _ _ _ s (q.incoming j dj).1
        by_cases di : q.D i
        · exact Or.inr di
        exact False.elim (c ⟨⟨⟨si, f, by simp⟩, di⟩, dj⟩)
    · intro hi
      rcases hi with f | ui
      · exact Or.inl (b.absorbR _ _ _ f s)
      · by_cases f : b.F none (some j)
        · exact Or.inl f
        have sj := b.trans _ _ _ (q.outgoing i ui).1 s
        by_cases uj : q.U j
        · exact Or.inr uj
        exact False.elim (d ⟨ui, ⟨sj, f, by simp⟩, uj⟩)
    · intro e
      rcases e with f | ⟨lo,hi⟩
      · exact nf f
      have si := lower_ok q i lo
      have sj := upper_ok q j hi
      rcases lo with f | di
      · exact nf (b.absorbR _ _ _ f sj)
      rcases hi with f | uj
      · exact nf (b.absorbL _ _ _ si f)
      exact a ⟨di,uj⟩

def neighbors (p : Order b) : Branch b.optional where
  D i := p.edge (some i) none ∧ ¬b.F (some i) none
  U i := p.edge none (some i) ∧ ¬b.F none (some i)
  incoming _ e := ⟨p.allowed _ _ e.1, e.2, by simp⟩
  outgoing _ e := ⟨p.allowed _ _ e.1, e.2, by simp⟩
  separate i d u := p.irrefl none (p.trans _ _ _ u.1 d.1)

theorem lower_neighbors (p : Order b) (i : V) :
    lower (neighbors p) i ↔ p.edge (some i) none := by
  constructor
  · intro e
    exact e.elim (p.contains _ _) And.left
  · intro e
    by_cases f : b.F (some i) none
    · exact Or.inl f
    exact Or.inr ⟨e, f⟩

theorem upper_neighbors (p : Order b) (i : V) :
    upper (neighbors p) i ↔ p.edge none (some i) := by
  constructor
  · intro e
    exact e.elim (p.contains _ _) And.left
  · intro e
    by_cases f : b.F none (some i)
    · exact Or.inl f
    exact Or.inr ⟨e, f⟩

def restrict (p : Order b) : Order (child (neighbors p)) where
  edge i j := p.edge (some i) (some j)
  contains := by
    intro i j e
    rcases e with f | ⟨d,u⟩
    · exact p.contains _ _ f
    exact p.trans _ _ _ ((lower_neighbors p i).mp d) ((upper_neighbors p j).mp u)
  allowed := by
    intro i j e
    refine ⟨p.allowed _ _ e, ?_, ?_⟩
    · intro d
      exact (lower_neighbors p i).mpr (p.trans _ _ _ e ((lower_neighbors p j).mp d))
    · intro u
      exact (upper_neighbors p j).mpr (p.trans _ _ _ ((upper_neighbors p i).mp u) e)
  irrefl _ := p.irrefl _
  trans _ _ _ := p.trans _ _ _

def joined (q : Branch b.optional) (r : Order (child q)) : Rel (Option V)
  | none, none => False
  | some i, none => lower q i
  | none, some j => upper q j
  | some i, some j => r.edge i j

def glue (q : Branch b.optional) (r : Order (child q)) : Order b where
  edge := joined q r
  contains := by
    intro i j
    cases i with
    | none =>
      cases j with
      | none => exact b.irrel none
      | some j => exact fun f => Or.inl f
    | some i =>
      cases j with
      | none => exact fun f => Or.inl f
      | some j => exact fun f => r.contains i j (Or.inl f)
  allowed := by
    intro i j
    cases i with
    | none =>
      cases j with
      | none => exact fun _ => b.refl _
      | some j => exact upper_ok q j
    | some i =>
      cases j with
      | none => exact lower_ok q i
      | some j => exact fun e => (r.allowed i j e).1
  irrefl := by
    intro i
    cases i with
    | none => exact id
    | some i => exact r.irrefl i
  trans := by
    intro i j k x y
    cases j with
    | none =>
      cases i with
      | none => exact False.elim x
      | some i =>
        cases k with
        | none => exact False.elim y
        | some k => exact r.contains i k (Or.inr ⟨x,y⟩)
    | some j =>
      cases i with
      | none =>
        cases k with
        | none => exact disjoint q j y x
        | some k => exact (r.allowed j k y).2.2 x
      | some i =>
        cases k with
        | none => exact (r.allowed i j x).2.1 y
        | some k => exact r.trans i j k x y

theorem neighbors_glue (q : Branch b.optional) (r : Order (child q)) :
    neighbors (glue q r) = q := by
  apply Branch.ext
  · intro i
    change (b.F (some i) none ∨ q.D i) ∧ ¬b.F (some i) none ↔ q.D i
    exact ⟨fun e => e.1.resolve_left e.2, fun d => ⟨Or.inr d, (q.incoming i d).2.1⟩⟩
  · intro i
    change (b.F none (some i) ∨ q.U i) ∧ ¬b.F none (some i) ↔ q.U i
    exact ⟨fun e => e.1.resolve_left e.2, fun u => ⟨Or.inr u, (q.outgoing i u).2.1⟩⟩

theorem glue_restrict (p : Order b) :
    glue (neighbors p) (restrict p) = p := by
  apply Order.ext
  intro i j
  cases i with
  | none =>
    cases j with
    | none => exact ⟨False.elim, p.irrefl none⟩
    | some j => exact upper_neighbors p j
  | some i =>
    cases j with
    | none => exact lower_neighbors p i
    | some j => exact Iff.rfl

/-- A dependent sum with its second component's constraints stated separately.
This also makes equality of the two data fields sufficient for equality. -/
structure Parts (R : Rel (Option V)) where
  q : Branch R
  t : Rel V
  good : Valid (remaining R q) t

theorem Parts.ext {R : Rel (Option V)} {x y : Parts R}
    (h : x.q = y.q) (e : x.t = y.t) : x = y := by
  cases x
  cases y
  cases h
  cases e
  rfl

def decompose (p : Order b) : Parts b.optional :=
  let t := select (child_optional (neighbors p)) (restrict p)
  ⟨neighbors p, t.val, t.property⟩

def assemble (x : Parts b.optional) : Order b :=
  glue x.q (complete (child_optional x.q) ⟨x.t, x.good⟩)

theorem assemble_decompose (p : Order b) : assemble (decompose p) = p := by
  change glue (neighbors p) (complete (child_optional (neighbors p))
    (select (child_optional (neighbors p)) (restrict p))) = p
  rw [complete_select]
  exact glue_restrict p

theorem decompose_assemble (x : Parts b.optional) : decompose (assemble x) = x := by
  let r := complete (child_optional x.q) ⟨x.t, x.good⟩
  have hn : neighbors (assemble x) = x.q := neighbors_glue x.q r
  refine Parts.ext hn ?_
  funext i j
  apply propext
  change (r.edge i j ∧ ¬(child (neighbors (assemble x))).F i j) ↔ x.t i j
  rw [hn]
  change ((child x.q).F i j ∨ x.t i j) ∧ ¬(child x.q).F i j ↔ x.t i j
  constructor
  · intro e
    exact e.1.resolve_left e.2
  · intro e
    have h : (child x.q).optional i j := by
      rw [child_optional]
      exact x.good.sub i j e
    exact ⟨Or.inr e,h.2.1⟩

abbrev SumOfBranches (R : Rel (Option V)) :=
  (q : Branch R) × Selection (remaining R q)

def toSum {R : Rel (Option V)} (x : Parts R) : SumOfBranches R :=
  ⟨x.q, ⟨x.t, x.good⟩⟩

def fromSum {R : Rel (Option V)} (x : SumOfBranches R) : Parts R :=
  ⟨x.fst, x.snd.val, x.snd.property⟩

/-- The structural deletion recurrence. Taking cardinalities for finite
label types gives the sum of the counts of the child graphs. -/
def deletion (b : Interval (Option V)) :
    Bijection (Selection b.optional) (SumOfBranches b.optional) where
  toFun t := toSum (decompose (complete (b := b) rfl t))
  invFun x := select (b := b) rfl (assemble (fromSum x))
  left_inv := by
    intro t
    change select (b := b) rfl (assemble (decompose (complete (b := b) rfl t))) = t
    rw [assemble_decompose, select_complete]
  right_inv := by
    intro x
    change toSum (decompose (complete (b := b) rfl
      (select (b := b) rfl (assemble (fromSum x))))) = x
    rw [complete_select, decompose_assemble]
    rfl

/-- C(∅) = 1, including the case in which the graph has isolated vertices. -/
def emptyGraph (V : Type u) : Bijection (Selection (fun (_ _ : V) => False)) PUnit where
  toFun _ := PUnit.unit
  invFun _ := ⟨fun _ _ => False, ⟨fun _ _ e => e, fun _ _ e _ => e, fun _ _ _ e _ _ => e⟩⟩
  left_inv := by
    intro t
    apply Subtype.ext
    funext i j
    apply propext
    exact ⟨False.elim, t.property.sub i j⟩
  right_inv := by intro x; cases x; rfl

/-! ## Natural-number version

The following small enumeration library avoids any dependency on a
cardinality library. All enumeration choices give the same natural number.
Only the finite-label theorem below uses this machinery.
-/

structure Enumeration (A : Type u) where
  items : List A
  unique : items.Nodup
  all : ∀ a : A, a ∈ items

namespace Enumeration

variable {A B : Type u}

private theorem once [DecidableEq A] {l : List A} (a : A) (h : l.Nodup)
    (ha : a ∈ l) : l.count a = 1 := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    obtain ⟨hb,hl⟩ := List.nodup_cons.mp h
    rw [List.count_cons]
    by_cases e : b = a
    · subst b
      simp [List.count_eq_zero_of_not_mem hb]
    · have hm : a ∈ l := (List.mem_cons.mp ha).resolve_left (Ne.symm e)
      simp [e, ih hl hm]

theorem same_size (a b : Enumeration A) : a.items.length = b.items.length := by
  classical
  apply List.Perm.length_eq
  apply List.perm_iff_count.mpr
  intro x
  rw [once x a.unique (a.all x), once x b.unique (b.all x)]

private theorem ndmap {l : List A} (h : l.Nodup) {f : A → B}
    (hinj : ∀ x y, f x = f y → x = y) : (l.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun {a b} ne he => ne (hinj a b he)) h

def transport (iso : Bijection A B) (ys : Enumeration B) : Enumeration A where
  items := ys.items.map iso.invFun
  unique := by
    apply ndmap ys.unique
    intro x y e
    rw [← iso.right_inv x, ← iso.right_inv y, e]
  all := fun a => List.mem_map.mpr ⟨iso.toFun a, ys.all _, iso.left_inv a⟩

private def tagged {F : A → Type u} (ys : ∀ a, Enumeration (F a)) (a : A) :
    List (Sigma F) :=
  (ys a).items.map (fun y => ⟨a,y⟩)

private theorem tagged_fst {F : A → Type u} (ys : ∀ a, Enumeration (F a))
    {a : A} {p : Sigma F} (h : p ∈ tagged ys a) : p.fst = a := by
  obtain ⟨x, _, e⟩ := List.mem_map.mp h
  exact congrArg Sigma.fst e.symm

private theorem sigma_unique {F : A → Type u} (ys : ∀ a, Enumeration (F a))
    {l : List A} (h : l.Nodup) : (l.flatMap (tagged ys)).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨ndmap (ys a).unique ?_, ih hl, ?_⟩
    · intro x y e
      exact eq_of_heq (Sigma.mk.inj e).2
    · intro p hp q hq eq
      obtain ⟨b,hb,hq'⟩ := List.mem_flatMap.mp hq
      have h1 := tagged_fst ys hp
      have h2 := tagged_fst ys hq'
      have he : a = b := h1.symm.trans ((congrArg Sigma.fst eq).trans h2)
      exact ha (he.symm ▸ hb)

def sigma {F : A → Type u} (xs : Enumeration A)
    (ys : ∀ a, Enumeration (F a)) : Enumeration (Sigma F) where
  items := xs.items.flatMap (tagged ys)
  unique := sigma_unique ys xs.unique
  all := by
    rintro ⟨x,y⟩
    exact List.mem_flatMap.mpr ⟨x, xs.all x, List.mem_map.mpr ⟨y, (ys x).all y, rfl⟩⟩

theorem sigma_size {F : A → Type u} (xs : Enumeration A)
    (ys : ∀ a, Enumeration (F a)) :
    (sigma xs ys).items.length = (xs.items.map (fun a => (ys a).items.length)).sum := by
  simp [sigma, tagged, List.length_flatMap]

private theorem trim (l : List A) :
    ∃ t : List A, t.Nodup ∧ ∀ a, a ∈ l → a ∈ t := by
  induction l with
  | nil => exact ⟨[],List.nodup_nil,fun _ h => h⟩
  | cons b l ih =>
    obtain ⟨t,ht,h⟩ := ih
    by_cases hb : b ∈ t
    · refine ⟨t,ht,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with eq | ha
      · exact eq.symm ▸ hb
      · exact h a ha
    · refine ⟨b::t, List.nodup_cons.mpr ⟨hb, ht⟩, ?_⟩
      intro a ha
      exact List.mem_cons.mpr ((List.mem_cons.mp ha).imp_right (h a))

theorem exists_of_list (l : List A) (h : ∀ a, a ∈ l) :
    Nonempty (Enumeration A) := by
  obtain ⟨t,ht,subset⟩ := trim l
  exact ⟨⟨t,ht,fun a => subset a (h a)⟩⟩

private def predicates : List A → List (A → Prop)
  | [] => [fun _ => False]
  | a :: l =>
    let t := predicates l
    t ++ t.map (fun p b => a = b ∨ p b)

private theorem pred_support (l : List A) (P : A → Prop) :
    (fun x => x ∈ l ∧ P x) ∈ predicates l := by
  induction l with
  | nil => simp [predicates]
  | cons a l ih =>
    rw [predicates]
    by_cases ha : P a
    · apply List.mem_append.mpr
      refine Or.inr (List.mem_map.mpr ⟨_, ih, ?_⟩)
      funext x
      by_cases e : a = x
      · subst x
        simp [ha]
      · simp [e, Ne.symm e]
    · have e : (fun x => x ∈ a :: l ∧ P x) = (fun x => x ∈ l ∧ P x) := by
        funext x
        by_cases ex : x = a
        · subst x
          simp [ha]
        · simp [ex]
      rw [e]
      exact List.mem_append.mpr (Or.inl ih)

private theorem pred_all (l : List A) (cover : ∀ a, a ∈ l) (P : A → Prop) :
    P ∈ predicates l := by
  have h : (fun x => x ∈ l ∧ P x) = P := by
    funext x
    exact propext ⟨And.right, fun hx => ⟨cover x,hx⟩⟩
  exact h ▸ pred_support l P

theorem selections (l : List A) (cover : ∀ a, a ∈ l) (R : Rel A) :
    Nonempty (Enumeration (Selection R)) := by
  classical
  let tuples := l.flatMap (fun a => l.map (fun b => (a,b)))
  have ht : ∀ p : A × A, p ∈ tuples := by
    rintro ⟨a,b⟩
    exact List.mem_flatMap.mpr ⟨a,cover a,List.mem_map.mpr ⟨b,cover b,rfl⟩⟩
  let rels : List (Rel A) := (predicates tuples).map (fun p i j => p (i,j))
  have hr : ∀ r : Rel A, r ∈ rels := by
    intro r
    exact List.mem_map.mpr ⟨_,pred_all tuples ht (fun ij => r ij.1 ij.2),rfl⟩
  let goods := rels.filter (fun r => decide (Valid R r))
  have hg : ∀ r ∈ goods, Valid R r := by
    intro r h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  apply exists_of_list (goods.attachWith (Valid R) hg)
  intro t
  apply (List.mem_attachWith hg t).mpr
  exact List.mem_filter.mpr ⟨hr _,decide_eq_true t.property⟩

end Enumeration

/-- Number of selections, with the conventional value zero if the type
is infinite. For a listed label set, Enumeration.selections proves finiteness. -/
noncomputable def count (R : Rel V) : Nat := by
  classical
  exact if h : Nonempty (Enumeration (Selection R)) then
    (Classical.choice h).items.length else 0

theorem count_eq {R : Rel V} (e : Enumeration (Selection R)) :
    count R = e.items.length := by
  unfold count
  rw [dif_pos (show Nonempty (Enumeration (Selection R)) from ⟨e⟩)]
  exact Enumeration.same_size _ _

theorem base_count (V : Type u) :
    count (fun (_ _ : V) => False) = 1 := by
  let unitEnum : Enumeration (PUnit.{u+1}) :=
    ⟨[PUnit.unit], by simp, by intro x; cases x; simp⟩
  rw [count_eq (Enumeration.transport (emptyGraph V) unitEnum)]
  rfl

theorem branch_finite (b : Interval (Option V)) (labels : List V)
    (cover : ∀ i, i ∈ labels) : Nonempty (Enumeration (Branch b.optional)) := by
  let vertices : List (Option V) := none :: labels.map some
  have hv : ∀ i, i ∈ vertices := by
    intro i
    cases i with
    | none => exact List.mem_cons.mpr (Or.inl rfl)
    | some i =>
      exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨i, cover i, rfl⟩))
  obtain ⟨e⟩ := Enumeration.selections vertices hv b.optional
  apply Enumeration.exists_of_list (e.items.map (fun t => ((deletion b).toFun t).fst))
  intro q
  let empty : Selection (remaining b.optional q) :=
    ⟨fun _ _ => False,
      ⟨fun _ _ h => False.elim h, fun _ _ h _ => h, fun _ _ _ h _ _ => h⟩⟩
  let a : SumOfBranches b.optional := ⟨q, empty⟩
  exact List.mem_map.mpr ⟨(deletion b).invFun a, e.all _,
    congrArg Sigma.fst ((deletion b).right_inv a)⟩

/-- For any listing of the labels and any enumeration of admissible
disjoint D and U, the branch sum is exactly the number of selections. -/
theorem deletion_count (b : Interval (Option V)) (labels : List V)
    (cover : ∀ i, i ∈ labels) (branches : Enumeration (Branch b.optional)) :
    count b.optional =
      (branches.items.map (fun q => count (remaining b.optional q))).sum := by
  let fibers := fun q : Branch b.optional =>
    Classical.choice (Enumeration.selections labels cover (remaining b.optional q))
  let total := Enumeration.sigma branches fibers
  rw [count_eq (Enumeration.transport (deletion b) total)]
  change (total.items.map (deletion b).invFun).length = _
  rw [List.length_map, Enumeration.sigma_size]
  have e : (fun q => (fibers q).items.length) =
      (fun q => count (remaining b.optional q)) := by
    funext q
    exact (count_eq (fibers q)).symm
  rw [e]

/-- The vertex deletion count, specialized to n + 1 labels encoded as
Option (Fin n). The branch enumeration is supplied by the theorem. -/
theorem finite_deletion (n : Nat) (b : Interval (Option (Fin n))) :
    ∃ branches : Enumeration (Branch b.optional),
    count b.optional =
      (branches.items.map (fun q => count (remaining b.optional q))).sum := by
  let labels : List (Fin n) := List.ofFn (fun i : Fin n => i)
  have cover : ∀ i, i ∈ labels := fun i => List.mem_ofFn.mpr ⟨i, rfl⟩
  obtain ⟨branches⟩ := branch_finite b labels cover
  exact ⟨branches, deletion_count b labels cover branches⟩

end T21.Pivot
