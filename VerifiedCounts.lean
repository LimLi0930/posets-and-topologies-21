import General

/-!
# A kernel-checkable algorithm for counting labeled partial orders

A vertex is deleted at each step. Its incidences are generated directly
from the current optional graph. The algorithm does not enumerate forced
arcs or consult precomputed counts. Its correctness uses the deletion
bijection on intervals. The empty graph is the only numerical base case.
-/
namespace T21.VerifiedCounts
open T21.Pivot T21.General

/-- At each step the first vertex is the pivot. -/
def Labels : Nat → Type
  | 0 => Empty
  | n+1 => Option (Labels n)

abbrev Graph (n : Nat) := Labels n → Labels n → Bool

/-- The diagonal is irrelevant and need never be materialized. -/
def arcs {n : Nat} (g : Graph n) : Rel (Labels n) :=
  fun i j => i ≠ j ∧ g i j = true

inductive Tag where
  | skip | down | up
  deriving DecidableEq

open Tag

def tags : Bool → Bool → List Tag
  | false, false => [skip]
  | true,  false => [skip, down]
  | false, true  => [skip, up]
  | true,  true  => [skip, down, up]

def prepend {A : Type} (t : Tag) (c : A → Tag) : Option A → Tag
  | none => t
  | some i => c i

def choices : (n : Nat) → (Labels n → Bool) → (Labels n → Bool) →
    List (Labels n → Tag)
  | 0, _, _ => [fun _ => skip]
  | n+1, a, b =>
    let rest := choices n (fun i => a (some i)) (fun i => b (some i))
    (tags (a none) (b none)).flatMap (fun t => rest.map (prepend t))

def branches {n : Nat} (g : Graph (n+1)) :=
  choices n (fun i => g (some i) none) (fun i => g none (some i))

/-- Erase the three rectangles of the deletion rule. -/
def cut {n : Nat} (g : Graph (n+1)) (c : Labels n → Tag) : Graph n :=
  fun i j =>
    g (some i) (some j) &&
    !(decide (c i = down) && decide (c j = up)) &&
    !(g (some i) none && !(decide (c i = down)) && decide (c j = down)) &&
    !(decide (c i = up) && g none (some j) && !(decide (c j = up)))

def solve : (n : Nat) → Graph n → Nat
  | 0, _ => 1
  | n+1, g => ((branches g).map (fun c => solve n (cut g c))).sum

def compute (n : Nat) := solve n (fun _ _ => true)

private theorem tags_ok (a b : Bool) (t : Tag) :
    t ∈ tags a b ↔ (t = down → a = true) ∧ (t = up → b = true) := by
  cases a <;> cases b <;> cases t <;> simp [tags]

private theorem choices_ok (n : Nat) (a b : Labels n → Bool) (c : Labels n → Tag) :
    c ∈ choices n a b ↔ ∀ i, c i ∈ tags (a i) (b i) := by
  induction n with
  | zero =>
    constructor
    · intro _ i
      exact Empty.elim i
    · intro _
      apply List.mem_singleton.mpr
      funext i
      exact Empty.elim i
  | succ n ih =>
    rw [choices]
    constructor
    · intro h
      obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp h
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
      intro i
      cases i with
      | none => exact ht
      | some i => exact (ih _ _ d).mp hd i
    · intro h
      refine List.mem_flatMap.mpr ⟨c none, h none, List.mem_map.mpr ?_⟩
      refine ⟨fun i => c (some i), (ih _ _ _).mpr (fun i => h (some i)), ?_⟩
      funext i
      cases i <;> rfl

private theorem choices_nodup (n : Nat) (a b : Labels n → Bool) :
    (choices n a b).Nodup := by
  induction n with
  | zero => simp [choices]
  | succ n ih =>
    have nd (x y : Bool) : (tags x y).Nodup := by cases x <;> cases y <;> decide
    rw [choices]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro t _
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ (ih _ _)
      intro x y ne e
      exact ne (funext fun i => congrFun e (some i))
    · apply List.Pairwise.imp _ (nd _ _)
      intro u v ne x hx y hy e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact ne (congrFun e none)

private def asBranch {n : Nat} (g : Graph (n+1))
    (c : {c // c ∈ branches g}) : Branch (arcs g) where
  D i := c.val i = down
  U i := c.val i = up
  incoming i h := ⟨by simp,
    ((tags_ok _ _ _).mp ((choices_ok _ _ _ _).mp c.property i)).1 h⟩
  outgoing i h := ⟨by simp,
    ((tags_ok _ _ _).mp ((choices_ok _ _ _ _).mp c.property i)).2 h⟩
  separate _ d u := Tag.noConfusion (d.symm.trans u)

private theorem asBranch_inj {n : Nat} (g : Graph (n+1))
    (c d : {c // c ∈ branches g}) (h : asBranch g c = asBranch g d) : c = d := by
  apply Subtype.ext
  funext i
  have hd : c.val i = down ↔ d.val i = down := Iff.of_eq (congrArg (fun q => q.D i) h)
  have hu : c.val i = up ↔ d.val i = up := Iff.of_eq (congrArg (fun q => q.U i) h)
  cases hx : c.val i <;> cases hy : d.val i <;> simp_all

private theorem asBranch_surj {n : Nat} (g : Graph (n+1)) (q : Branch (arcs g)) :
    ∃ c : {c // c ∈ branches g}, asBranch g c = q := by
  classical
  let c : Labels n → Tag := fun i => if q.D i then down else if q.U i then up else skip
  have hd (i) : c i = down ↔ q.D i := by
    by_cases d : q.D i <;> by_cases u : q.U i <;> simp [c, d, u]
  have hu (i) : c i = up ↔ q.U i := by
    by_cases d : q.D i
    · have u : ¬q.U i := q.separate i d
      simp [c,d,u]
    · simp [c,d]
  have h : c ∈ branches g := by
    apply (choices_ok _ _ _ _).mpr
    intro i
    exact (tags_ok _ _ _).mpr
      ⟨fun e => (q.incoming i ((hd i).mp e)).2, fun e => (q.outgoing i ((hu i).mp e)).2⟩
  exact ⟨⟨c,h⟩, Branch.ext hd hu⟩

private def listBranches {n : Nat} (g : Graph (n+1)) :
    Enumeration (Branch (arcs g)) where
  items := (branches g).attach.map (asBranch g)
  unique := by
    have nd : ((branches g).attach.map Subtype.val).Nodup := by
      change (branches g).attach.unattach.Nodup
      rw [List.unattach_attach]
      exact choices_nodup _ _ _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.pairwise_map.mp nd)
    exact fun ne e => ne (congrArg Subtype.val (asBranch_inj g _ _ e))
  all := by
    intro q
    obtain ⟨c,h⟩ := asBranch_surj g q
    exact List.mem_map.mpr ⟨c, List.mem_attach _ _, h⟩


private theorem cut_correct {n : Nat} (g : Graph (n+1)) (c : {c // c ∈ branches g}) :
    arcs (cut g c.val) = remaining (arcs g) (asBranch g c) := by
  funext i j
  have h (x : Bool) : ((!x) = true) ↔ ¬x = true := by cases x <;> decide
  have hh : ((some i : Labels (n+1)) ≠ some j) ↔ i ≠ j :=
    ⟨fun ne e => ne (congrArg some e), fun ne e => ne (Option.some.inj e)⟩
  have hi : (some i : Labels (n+1)) ≠ none := by simp
  have hj : (none : Labels (n+1)) ≠ some j := by simp
  simp only [arcs, remaining, asBranch, cut, h, Bool.and_eq_true, decide_eq_true_eq,
    hh, iff_true_intro hi, iff_true_intro hj, true_and, and_assoc]

private def labels : (n : Nat) → List (Labels n)
  | 0 => []
  | n+1 => none :: (labels n).map some

private theorem labels_all (n : Nat) (i : Labels n) : i ∈ labels n := by
  induction n with
  | zero => exact Empty.elim i
  | succ n ih =>
    cases i with
    | none => exact List.mem_cons_self
    | some i => exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨i,ih i,rfl⟩))

private theorem step {n : Nat} {R : Rel (Option (Labels n))}
    (b : Interval (Option (Labels n))) (h : b.optional = R) (e : Enumeration (Branch R)) :
    count R = (e.items.map (fun q => count (remaining R q))).sum ∧
    ∀ q : Branch R, ∃ t : Interval (Labels n), t.optional = remaining R q := by
  subst R
  exact ⟨deletion_count b (labels n) (labels_all n) e, fun q => ⟨child q, child_optional q⟩⟩

/-- Correctness for every optional graph arising from an interval. -/
theorem solve_correct (n : Nat) (g : Graph n) (b : Interval (Labels n))
    (h : b.optional = arcs g) : count (arcs g) = solve n g := by
  induction n with
  | zero =>
    have empty : arcs g = fun _ _ => False := by
      funext i
      exact Empty.elim i
    rw [empty, base_count]
    rfl
  | succ n ih =>
    obtain ⟨eq,children⟩ := step (n := n) b h (listBranches g)
    rw [eq, solve]
    apply congrArg List.sum
    change (((branches g).attach.map (asBranch g)).map _) = _
    rw [List.map_map, ← List.attach_map_val (l := branches g)]
    apply List.map_congr_left
    intro c _
    obtain ⟨t,ht⟩ := children (asBranch g c)
    have he := cut_correct g c
    change count (remaining (arcs g) (asBranch g c)) = _
    rw [← he]
    exact ih _ t (ht.trans he.symm)

def numbering : (n : Nat) → Bijection (Labels n) (Fin n)
  | 0 => ⟨Empty.elim, Fin.elim0, fun i => Empty.elim i, fun i => Fin.elim0 i⟩
  | n+1 =>
    let f := numbering n
    let p := pivotZero n
    { toFun := fun i => p.invFun (Option.map f.toFun i)
      invFun := fun i => Option.map f.invFun (p.toFun i)
      left_inv := by
        intro i
        rw [p.right_inv]
        cases i <;> simp [f.left_inv]
      right_inv := by
        intro i
        have e : ∀ x : Option (Fin n), Option.map f.toFun (Option.map f.invFun x) = x := by
          intro x
          cases x <;> simp [f.right_inv]
        rw [e, p.left_inv] }

/-- A pure terminating program computes the number of labeled orders. -/
theorem compute_correct (n : Nat) : posets n = compute n := by
  let g : Graph n := fun _ _ => true
  have h : (unrestricted (Labels n)).optional = arcs g := by
    rw [unrestricted_optional]
    funext i j
    simp [arcs, g, offDiagonal]
  rw [posets_count_on (numbering n), ← unrestricted_optional, h]
  exact solve_correct n g _ h

end T21.VerifiedCounts
