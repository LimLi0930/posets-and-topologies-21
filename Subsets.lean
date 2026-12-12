import Grouping

/-! Enumerate subsets by adjoining each label once, and group them by size. -/
namespace T21.Subsets

open T21.Pivot T21.Grouping

variable {V : Type} {n k : Nat}

def labels (n : Nat) : Enumeration (Fin n) where
  items := List.ofFn fun i => i
  all i := List.mem_ofFn.mpr ⟨i, rfl⟩
  unique := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact fun eq => Nat.ne_of_lt hij (congrArg Fin.val eq)

theorem labels_length (n : Nat) : (labels n).items.length = n := by simp [labels]

noncomputable def select (xs : List V) (P : V → Prop) : List V := by
  classical
  exact xs.filter fun x => decide (P x)

theorem mem_select (xs : List V) (P : V → Prop) (x : V) :
    x ∈ select xs P ↔ x ∈ xs ∧ P x := by simp [select]

noncomputable def restrict (e : Enumeration V) (P : V → Prop) :
    Enumeration {x // P x} where
  items := (select e.items P).attachWith P (fun x h => ((mem_select _ _ x).mp h).2)
  all x := (List.mem_attachWith _ x).mpr ((mem_select _ _ _).mpr ⟨e.all _, x.property⟩)
  unique := by
    have h : (select e.items P).Nodup := List.Pairwise.filter _ e.unique
    have gen (ys : List V) (H : ∀ x, x ∈ ys → P x) (nd : ys.Nodup) :
        (ys.attachWith P H).Nodup := by
      induction ys with
      | nil => simp
      | cons x ys ih =>
        obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
        rw [List.attachWith_cons, List.nodup_cons]
        exact ⟨fun m => fresh ((List.mem_attachWith _ _).mp m), ih _ tail⟩
    exact gen _ _ h

theorem restrict_length (e : Enumeration V) (P : V → Prop) :
    (restrict e P).items.length = (select e.items P).length :=
  List.length_attachWith

theorem split_length (xs : List V) (P : V → Prop) :
    (select xs P).length + (select xs (fun x => ¬ P x)).length = xs.length := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : P x <;> simp [select, List.filter_cons, h] at ih ⊢ <;> omega

def insert (a : V) (P : V → Prop) : V → Prop := fun x => x = a ∨ P x

def sets : List V → List (V → Prop)
  | [] => [fun _ => False]
  | a :: xs => sets xs ++ (sets xs).map (insert a)

theorem mem_sets (xs : List V) (P : V → Prop) :
    P ∈ sets xs ↔ ∀ x, P x → x ∈ xs := by
  classical
  induction xs generalizing P with
  | nil =>
    simp only [sets, List.mem_singleton, List.not_mem_nil]
    constructor
    · rintro rfl _ h; exact h
    · exact fun h => funext fun x => propext ⟨h x, False.elim⟩
  | cons a xs ih =>
    simp only [sets, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (h | ⟨q, h, rfl⟩) x hx
      · exact List.mem_cons_of_mem _ (h x hx)
      · exact List.mem_cons.mpr (hx.imp_right (h x))
    · intro h
      by_cases p : P a
      · right
        refine ⟨fun x => P x ∧ x ≠ a, fun x hx =>
          (List.mem_cons.mp (h x hx.1)).resolve_left hx.2, ?_⟩
        funext x
        by_cases e : x = a
        · subst x; simp [insert, p]
        · simp [insert, e]
      · left
        exact fun x hx => (List.mem_cons.mp (h x hx)).resolve_left fun e => p (e ▸ hx)

theorem sets_nodup (xs : List V) (nd : xs.Nodup) : (sets xs).Nodup := by
  induction xs with
  | nil => simp [sets]
  | cons a xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have avoid (P : V → Prop) (m : P ∈ sets xs) : ¬ P a :=
      fun p => fresh ((mem_sets _ _).mp m a p)
    refine List.pairwise_append.mpr ⟨ih tail, List.pairwise_map.mpr ?_, ?_⟩
    · apply List.Pairwise.imp_of_mem _ (ih tail)
      intro p q hp hq ne e
      apply ne
      funext x
      by_cases h : x = a
      · subst x; exact propext (iff_of_false (avoid _ hp) (avoid _ hq))
      · simpa [insert, h] using congrFun e x
    · intro p hp q hq e
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
      exact avoid _ hp (e.symm ▸ (show insert a r a from .inl rfl))

def powerset (e : Enumeration V) : Enumeration (V → Prop) where
  items := sets e.items
  unique := sets_nodup _ e.unique
  all _ := (mem_sets _ _).mpr fun x _ => e.all x

def choose : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => choose n (k+1) + choose n k

private theorem away {xs : List V} {a : V} (h : a ∉ xs) (p : V → Prop) :
    select xs (insert a p) = select xs p := by
  unfold select
  apply List.filter_congr
  intro x m
  have ne : x ≠ a := fun e => h (e ▸ m)
  simp [insert, ne]

theorem choose_size (xs : List V) (nd : xs.Nodup) (k : Nat) :
    (select (sets xs) (fun p => (select xs p).length = k)).length = choose xs.length k := by
  classical
  induction xs generalizing k with
  | nil => cases k <;> simp [sets, select, choose]
  | cons a xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have left (p : V → Prop) (m : p ∈ sets xs) : select (a :: xs) p = select xs p := by
      have h : ¬ p a := fun ha => fresh ((mem_sets _ _).mp m a ha)
      simp [select, List.filter_cons, h]
    have right (p : V → Prop) : select (a :: xs) (insert a p) = a :: select xs p := by
      have h : insert a p a := .inl rfl
      rw [← away fresh p]
      simp [select, List.filter_cons, h]
    have split : (select (sets (a :: xs)) (fun p => (select (a :: xs) p).length = k)).length =
        (select (sets xs) (fun p => (select xs p).length = k)).length +
        (select (sets xs) (fun p => (select xs p).length + 1 = k)).length := by
      unfold select
      rw [sets, List.filter_append, List.length_append, List.filter_map, List.length_map]
      congr 2
      · apply List.filter_congr
        intro p m
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        exact Iff.of_eq (congrArg (fun l : List V => l.length = k) (left p m))
      · apply List.filter_congr
        intro p _
        apply Bool.eq_iff_iff.mpr
        simp only [Function.comp_apply, decide_eq_true_eq]
        exact Iff.of_eq (congrArg (fun l : List V => l.length = k) (right p))
    rw [split, ih tail k, List.length_cons]
    cases k with
    | zero =>
      have z : choose xs.length 0 = 1 := by cases xs.length <;> rfl
      rw [z, choose]
      unfold select
      rw [List.filter_eq_nil_iff.mpr (by simp)]
      rfl
    | succ k =>
      simp only [Nat.succ.injEq]
      rw [ih tail k, choose]

noncomputable def size (p : Fin n → Prop) : Nat :=
  (select (labels n).items p).length

abbrev Subset (n k : Nat) := {p : Fin n → Prop // size p = k}

noncomputable def subsets (n k : Nat) : Enumeration (Subset n k) :=
  restrict (powerset (labels n)) fun p => size p = k

theorem subsets_length (n k : Nat) :
    (subsets n k).items.length = choose n k := by
  rw [subsets, restrict_length]
  exact (choose_size _ (labels n).unique k).trans (congrArg (fun x => choose x k) (labels_length n))

end T21.Subsets
