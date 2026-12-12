import Antichains

/-! The binomial moments of the number of minima are ideal moments. -/
namespace T21.Marked

open T21.FirstLayers T21.Pivot T21.General T21.Subsets T21.Layers
open T21.Arithmetic (factorial binom marked sumBelow)

variable {A B V W K : Type} {m n k : Nat}

theorem choose_zero (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_lt (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose, ih _ (by omega), ih k (by omega)]

theorem factorial_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem choose_factor (n k : Nat) (h : k ≤ n) :
    choose n k * (factorial k * factorial (n-k)) = factorial n := by
  induction k generalizing n with
  | zero => rw [choose_zero, Nat.one_mul, factorial, Nat.one_mul, Nat.sub_zero]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.succ_sub_succ, factorial, Nat.mul_assoc (k+1), ← Nat.mul_assoc,
        Nat.mul_comm (choose _ _), Antichains.choose_step, Nat.mul_assoc,
        ih _ (by omega), factorial]

theorem choose_eq_binom (n k : Nat) : choose n k = binom n k := by
  unfold binom
  split
  · next h =>
      rw [← choose_factor n k h, Nat.mul_div_cancel _ (Nat.mul_pos (factorial_pos _)
        (factorial_pos _))]
  · next h => exact choose_lt _ _ (by omega)

theorem trim (f : Nat → Nat) (k : Nat) (h : ∀ j, j < k → f j = 0) (n : Nat) :
    sumBelow f n = sumBelow (fun i => f (k+i)) (n-k) := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    rw [sumBelow, ih]
    by_cases e : n < k
    · rw [h n e, Nat.sub_eq_zero_of_le (by omega), Nat.sub_eq_zero_of_le (by omega)]
      rfl
    · rw [show n+1-k = n-k+1 by omega, sumBelow]
      simp [show k+(n-k) = n by omega]

theorem as_range (f : Nat → Nat) (n : Nat) :
    sumBelow f n = ((List.range n).map f).sum := by
  have append (xs : List Nat) (x : Nat) : (xs ++ [x]).sum = xs.sum + x := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.cons_append, List.sum_cons, ih, Nat.add_assoc]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumBelow, ih, List.range_succ, List.map_append, List.map_cons, List.map_nil, append]

abbrev Tagged (P : Poset (Fin n)) (k : Nat) :=
  {s : Subset n k // ∀ x, s.val x → Minimal P x}

private theorem agree (P : Poset (Fin n)) (p : Fin n → Prop)
    (h : ∀ x, p x → Minimal P x) :
    Subsets.select (minima P) p = Subsets.select (labels n).items p := by
  unfold minima Subsets.select
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun t => t.1, fun t => ⟨t, h _ t⟩⟩

noncomputable def tagSet (P : Poset (Fin n)) (k : Nat) :=
  Subsets.select (sets (minima P)) (fun p => (Subsets.select (minima P) p).length = k)

theorem mem_tagSet (P : Poset (Fin n)) (p : Fin n → Prop) :
    p ∈ tagSet P k ↔ (∀ x, p x → Minimal P x) ∧ size p = k := by
  rw [tagSet, mem_select, mem_sets]
  simp only [mem_minima]
  constructor <;> rintro ⟨h, e⟩
  · exact ⟨h, (congrArg List.length (agree P p h)).symm.trans e⟩
  · exact ⟨h, (congrArg List.length (agree P p h)).trans e⟩

noncomputable def tagEnum (P : Poset (Fin n)) (k : Nat) : Enumeration (Tagged P k) := by
  let xs := tagSet P k
  let e : Enumeration {p // p ∈ xs} := {
    items := xs.attach
    unique := by
      have h : xs.Nodup := List.Pairwise.filter _ (sets_nodup _ (minima_nodup P))
      have bare : xs.attach.map Subtype.val = xs := by simp
      have : (xs.attach.map Subtype.val).Nodup := bare.symm ▸ h
      exact List.Pairwise.imp (fun ne e => ne (congrArg Subtype.val e))
        (List.pairwise_map.mp this)
    all p := List.mem_attach _ _ }
  let f : Bijection (Tagged P k) {p // p ∈ xs} := {
    toFun t := ⟨t.val.val, (mem_tagSet _ _).mpr ⟨t.property, t.val.property⟩⟩
    invFun p := ⟨⟨p.val, ((mem_tagSet _ _).mp p.property).2⟩, ((mem_tagSet _ _).mp p.property).1⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  exact Enumeration.transport f e

theorem tag_count (P : Poset (Fin n)) (k : Nat) :
    (tagEnum P k).items.length = choose (minima P).length k := by
  unfold tagEnum Enumeration.transport
  simp only [List.length_map, List.length_attach]
  exact choose_size _ (minima_nodup P) k

noncomputable def allTags (n k : Nat) :=
  Enumeration.sigma (Classical.choice (poset_finite n)) (fun P => tagEnum P k)

theorem tag_total (n k : Nat) :
    (allTags n k).items.length = marked n (layer n) k := by
  let f := fun j => choose j k * layer n j
  have z (j : Nat) (h : j < k) : f j = 0 := by simp [f, choose_lt j k h]
  have a : sumBelow f (n+1) = marked n (layer n) k := by
    rw [trim f k z, marked]
    simp only [f, choose_eq_binom]
  rw [← a, as_range, allTags, Enumeration.sigma_size]
  simp only [tag_count]
  have g := Grouping.group_sum (Classical.choice (poset_finite n)).items
    (fun P => (minima P).length) (fun j => choose j k) n minima_le
  rw [g]
  simp only [f, layer, Nat.mul_comm]

abbrev Given (p : V → Prop) := {P : Poset V // ∀ x, p x → Minimal P x}
abbrev StrictGiven (p : V → Prop) := {R : Strict V // ∀ x, p x → ∀ y, ¬ R.lt y x}

def bySet (n k : Nat) :
    Bijection ((P : Poset (Fin n)) × Tagged P k) ((s : Subset n k) × Given s.val) where
  toFun a := ⟨a.snd.val, ⟨a.fst, a.snd.property⟩⟩
  invFun a := ⟨a.snd.val, ⟨a.fst, a.snd.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def givenStrict (p : V → Prop) : Bijection (Given p) (StrictGiven p) := by
  apply lift (posetStrict V)
  intro P
  change (∀ x, p x → Minimal P x) ↔ ∀ x, p x → ∀ y, ¬(P.le y x ∧ y ≠ x)
  exact ⟨fun h x a y u => u.2 (h x a y u.1), fun h x a y u =>
    Classical.byContradiction (fun ne => h x a y ⟨u, ne⟩)⟩

def moveGiven (p : V → Prop) (f : Bijection W V) :
    Bijection (StrictGiven p) (StrictGiven (p ∘ f.toFun)) := by
  apply lift (renameStrict (rev f))
  intro R
  change (∀ x, p x → ∀ y, ¬ R.lt y x) ↔
      ∀ x, p (f.toFun x) → ∀ y, ¬ R.lt (f.toFun y) (f.toFun x)
  refine ⟨fun u _ h _ => u _ h _, ?_⟩
  intro u x h y
  have v := u (f.invFun x)
  rw [f.right_inv] at v
  have w := v h (f.invFun y)
  rwa [f.right_inv] at w

/-- A downward-closed subset, including the empty set and the whole set. -/
abbrev Ideal (R : Strict V) :=
  {d : V → Prop // ∀ x y, R.lt x y → d y → d x}

abbrev Decorated (V K : Type) := (R : Strict V) × (K → Ideal R)

def decoratedRel (D : Decorated V K) : Sum V K → Sum V K → Prop
  | .inl x, .inl y => D.fst.lt y x
  | .inr i, .inl y => (D.snd i).val y
  | _, .inr _ => False

/-- Reverse the strict order on the unmarked labels. Then each marked
point's strict upper set becomes one ideal, with no nonemptiness constraint. -/
def decorate (p : Sum V K → Prop) (l : ∀ v, ¬ p (.inl v)) (r : ∀ i, p (.inr i)) :
    Bijection (StrictGiven p) (Decorated V K) where
  toFun R := ⟨{
    lt x y := R.val.lt (.inl y) (.inl x)
    irrefl x := R.val.irrefl _
    trans _ _ _ h g := R.val.trans _ _ _ g h },
    fun i => ⟨fun y => R.val.lt (.inr i) (.inl y), fun _ _ h g => R.val.trans _ _ _ g h⟩⟩
  invFun D := ⟨{
    lt := decoratedRel D
    irrefl := by
      intro x
      cases x with
      | inl x => exact D.fst.irrefl x
      | inr _ => exact id
    trans := by
      intro x y z h g
      cases x <;> cases y <;> cases z
      · exact D.fst.trans _ _ _ g h
      · exact g
      · exact False.elim h
      · exact g
      · exact (D.snd _).property _ _ g h
      · exact g
      · exact False.elim h
      · exact g },
    by
      rintro (x | i) h y
      · exact False.elim (l _ h)
      · cases y <;> exact id⟩
  left_inv R := by
    apply Subtype.ext
    apply Strict.ext
    intro x y
    cases y with
    | inl y => cases x <;> rfl
    | inr i => cases x <;> exact iff_of_false id (R.property _ (r i) _)
  right_inv _ := rfl

noncomputable def toDecorated (s : Subset n k) (h : m + k = n) :
    Bijection (Given s.val) (Decorated (Fin m) (Fin k)) := by
  let l := outside s h
  let r := inside s
  let f := split s.val l r
  exact comp (givenStrict s.val) (comp (moveGiven s.val f)
    (decorate _ (fun x => (l.toFun x).property) (fun i => (r.toFun i).property)))

def cons (V : Type) (k : Nat) :
    Bijection (Fin (k+1) → V) ((_:V) × (Fin k → V)) where
  toFun f := ⟨f 0, fun i => f i.succ⟩
  invFun a := Fin.cases (motive := fun _ => V) a.fst a.snd
  left_inv f := by funext i; induction i using Fin.cases <;> rfl
  right_inv _ := rfl

def vectors (e : Enumeration V) : (k : Nat) → Enumeration (Fin k → V)
  | 0 => {
    items := [Fin.elim0]
    unique := by simp
    all f := List.mem_singleton.mpr (funext fun i => Fin.elim0 i) }
  | k+1 => Enumeration.transport (cons V k)
      (Enumeration.sigma e (fun _ => vectors e k))

theorem vectors_size (e : Enumeration V) (k : Nat) :
    (vectors e k).items.length = e.items.length ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [vectors, Nat.pow_succ, Nat.mul_comm, ← ih]
    exact uniform_sum e (fun _ => identityIso _) (vectors e k) (cons V k) _

noncomputable def orders (m : Nat) : Enumeration (Strict (Fin m)) :=
  Enumeration.transport (rev (posetStrict _)) (Classical.choice (poset_finite m))

noncomputable def ideals (R : Strict (Fin m)) : Enumeration (Ideal R) :=
  restrict (powerset (labels m)) (fun d => ∀ x y, R.lt x y → d y → d x)

noncomputable def decorated (m k : Nat) : Enumeration (Decorated (Fin m) (Fin k)) :=
  Enumeration.sigma (orders m) (fun R => vectors (ideals R) k)

/-- Sum over actual strict partial orders of the kth powers of their ideal counts. -/
noncomputable def moment (m k : Nat) :=
  ((orders m).items.map fun R => (ideals R).items.length ^ k).sum

theorem moment_size (m k : Nat) : (decorated m k).items.length = moment m k := by
  rw [decorated, Enumeration.sigma_size]
  simp only [vectors_size, moment]

theorem marked_moment (n k : Nat) (h : k ≤ n) :
    marked n (layer n) k = binom n k * moment (n-k) k := by
  rw [← tag_total, ← choose_eq_binom, ← subsets_length, ← moment_size]
  exact uniform_sum (subsets n k) (fun s => toDecorated s (Nat.sub_add_cancel h))
    (decorated (n-k) k) (bySet n k) (allTags n k)

end T21.Marked
