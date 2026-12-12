import VerifiedCounts

/-!
# Symmetry of the deletion algorithm on interval graphs

A change of labels preserves the count of valid selections. The recursive
solver inherits this symmetry on graphs represented by intervals, and every
generated child of such a graph is again represented by an interval.
-/
namespace T21.Symmetry

open T21.Pivot T21.VerifiedCounts T21.VerifiedCounts.Tag

variable {n : Nat}

/-- An admissible graph is the optional graph of some interval. -/
def Admissible (g : Graph n) : Prop := ∃ b : Interval (Labels n), b.optional = arcs g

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


private def asBranch {n : Nat} (g : Graph (n+1))
    (c : {c // c ∈ branches g}) : Branch (arcs g) where
  D i := c.val i = down
  U i := c.val i = up
  incoming i h := ⟨by simp,
    ((tags_ok _ _ _).mp ((choices_ok _ _ _ _).mp c.property i)).1 h⟩
  outgoing i h := ⟨by simp,
    ((tags_ok _ _ _).mp ((choices_ok _ _ _ _).mp c.property i)).2 h⟩
  separate _ d u := Tag.noConfusion (d.symm.trans u)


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


private theorem child_exists {R : Rel (Option (Labels n))}
    (b : Interval (Option (Labels n))) (h : b.optional = R) (q : Branch R) :
    ∃ t : Interval (Labels n), t.optional = remaining R q := by
  subst R
  exact ⟨child q, child_optional q⟩

theorem admissible_cut {g : Graph (n+1)} (h : Admissible g)
    (c : Labels n → Tag) (hc : c ∈ branches g) : Admissible (cut g c) := by
  obtain ⟨b,hb⟩ := h
  unfold Admissible
  rw [cut_correct g ⟨c,hc⟩]
  exact child_exists (n := n) b hb _

private def pull {R S : Rel (Labels n)} (p : Labels n → Labels n)
    (e : ∀ i j, S i j ↔ R (p i) (p j)) (t : Selection R) : Selection S :=
  ⟨fun i j => t.val (p i) (p j), {
    sub := fun x y h => (e x y).mpr (t.property.sub _ _ h)
    asymm := fun _ _ => t.property.asymm _ _
    close := fun x _ z a b r => t.property.close _ _ _ a b ((e x z).mp r) }⟩

private def permute {R S : Rel (Labels n)} (p : Bijection (Labels n) (Labels n))
    (e : ∀ i j, S i j ↔ R (p.toFun i) (p.toFun j)) :
    Bijection (Selection R) (Selection S) where
  toFun := pull p.toFun e
  invFun := pull p.invFun (by
    intro i j
    rw [e, p.right_inv, p.right_inv])
  left_inv t := by
    apply Subtype.ext
    funext i j
    simp [pull, p.right_inv]
  right_inv t := by
    apply Subtype.ext
    funext i j
    simp [pull, p.left_inv]

theorem rename {g h : Graph n} (p : Bijection (Labels n) (Labels n))
    (e : ∀ i j, h i j = g (p.toFun i) (p.toFun j)) (ok : Admissible g) :
    Admissible h ∧ solve n g = solve n h := by
  obtain ⟨b,hb⟩ := ok
  let t : Interval (Labels n) := {
    S i j := b.S (p.toFun i) (p.toFun j)
    F i j := b.F (p.toFun i) (p.toFun j)
    refl i := b.refl _
    trans _ _ _ := b.trans _ _ _
    sub _ _ := b.sub _ _
    irrel _ := b.irrel _
    absorbL _ _ _ := b.absorbL _ _ _
    absorbR _ _ _ := b.absorbR _ _ _ }
  have ne (i j) : p.toFun i ≠ p.toFun j ↔ i ≠ j :=
    ⟨fun d eq => d (congrArg p.toFun eq), fun d eq =>
      d ((p.left_inv _).symm.trans ((congrArg p.invFun eq).trans (p.left_inv _)))⟩
  have arc (i j) : arcs h i j ↔ arcs g (p.toFun i) (p.toFun j) := by
    unfold arcs
    rw [e, ne]
  have ht : t.optional = arcs h := by
    funext i j
    apply propext
    rw [arc, ← hb]
    simp only [t, Interval.optional, ne]
  refine ⟨⟨t,ht⟩, ?_⟩
  obtain ⟨xs⟩ := Enumeration.selections (labels n) (labels_all n) (arcs h)
  rw [← solve_correct n g b hb, ← solve_correct n h t ht,
    count_eq (Enumeration.transport (permute p arc) xs), count_eq xs]
  exact List.length_map _

end T21.Symmetry
