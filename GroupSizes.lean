import Rotation
import Grouping

/-!
# A canonical wheel on the seven class sizes

Renaming the vertices inside each class does not change the count.
The canonical labels are pairs consisting of a color and an index in that
color. All rotations and reflections also act on these seven sizes.
-/

namespace T21.GroupSizes

open T21.Pivot T21.Grouping T21.Rotation
open T21.Colors (Color Pair)

variable {V W : Type}

private def reverse {A B : Type} (f : Bijection A B) : Bijection B A :=
  ⟨f.invFun, f.toFun, f.right_inv, f.left_inv⟩

theorem count_bijection {R : Rel V} {S : Rel W}
    (f : Bijection (Selection R) (Selection S)) : count R = count S := by
  by_cases h : Nonempty (Enumeration (Selection S))
  · obtain ⟨e⟩ := h
    rw [count_eq (Enumeration.transport f e), count_eq e]
    exact List.length_map f.invFun
  · have g : ¬Nonempty (Enumeration (Selection R)) :=
      fun ⟨e⟩ => h ⟨Enumeration.transport (reverse f) e⟩
    unfold count
    rw [dif_neg g, dif_neg h]

private def pull {c : V → Color} {d : W → Color} (f : Bijection V W)
    (h : ∀ x, d (f.toFun x) = c x) (p : Selection (wheel d)) : Selection (wheel c) :=
  ⟨fun x y => p.val (f.toFun x) (f.toFun y), {
    sub x y a := by
      obtain ⟨e,ne⟩ := p.property.sub _ _ a
      exact ⟨by rw [← h x, ← h y]; exact e, fun eq => ne (congrArg f.toFun eq)⟩
    asymm _ _ := p.property.asymm _ _
    close x y z a b e := by
      apply p.property.close _ _ _ a b
      refine ⟨?_, fun eq => e.2 ?_⟩
      · rw [h x,h z]; exact e.1
      · exact (f.left_inv _).symm.trans ((congrArg f.invFun eq).trans (f.left_inv _)) }⟩

/-- Any color-preserving renaming gives a bijection of valid selections. -/
def rename {c : V → Color} {d : W → Color} (f : Bijection V W)
    (h : ∀ x, d (f.toFun x) = c x) :
    Bijection (Selection (wheel c)) (Selection (wheel d)) where
  toFun := pull (reverse f) (fun y => (h _).symm.trans (congrArg d (f.right_inv y)))
  invFun := pull f h
  left_inv p := by
    apply Subtype.ext
    funext x y
    change p.val (f.invFun (f.toFun x)) (f.invFun (f.toFun y)) = p.val x y
    rw [f.left_inv,f.left_inv]
  right_inv p := by
    apply Subtype.ext
    funext x y
    change p.val (f.toFun (f.invFun x)) (f.toFun (f.invFun y)) = p.val x y
    rw [f.right_inv,f.right_inv]

def sizes (e : Enumeration V) (c : V → Color) (i : Color) : Nat :=
  (e.items.filter (fun x => decide (c x = i))).length

private def fiber (e : Enumeration V) (c : V → Color) (i : Color) :
    Enumeration {x : V // c x = i} :=
  let xs := e.items.filter (fun x => decide (c x = i))
  let proof := fun x (h : x ∈ xs) => of_decide_eq_true (List.mem_filter.mp h).2
  { items := xs.attachWith _ proof
    unique := by
      have nd : ((xs.attachWith _ proof).map Subtype.val).Nodup := by
        rw [List.attachWith_map_subtype_val]
        exact List.filter_sublist.nodup e.unique
      exact List.Pairwise.imp (fun {_ _} ne eq => ne (congrArg Subtype.val eq))
        (List.pairwise_map.mp nd)
    all x := (List.mem_attachWith proof x).mpr
      (List.mem_filter.mpr ⟨e.all x.val, decide_eq_true x.property⟩) }

private noncomputable def index (e : Enumeration V) (c : V → Color) (i : Color) :
    Bijection {x : V // c x = i} (Fin (sizes e c i)) := by
  have eq : (fiber e c i).items.length = sizes e c i := List.length_attachWith
  rw [← eq]
  exact enumFin (fiber e c i)

/-- No numbering convention for members of each class affects the count. -/
def Label (m : Color → Nat) := {a : Color × Nat // a.2 < m a.1}

def color {m : Color → Nat} (a : Label m) := a.val.1

private noncomputable def byColor (e : Enumeration V) (c : V → Color) :
    Bijection V (Label (sizes e c)) where
  toFun x := ⟨(c x, ((index e c (c x)).toFun ⟨x,rfl⟩).val),
    ((index e c (c x)).toFun ⟨x,rfl⟩).isLt⟩
  invFun a := ((index e c a.val.1).invFun ⟨a.val.2, a.property⟩).val
  left_inv x := congrArg Subtype.val ((index e c (c x)).left_inv ⟨x,rfl⟩)
  right_inv := by
    rintro ⟨⟨i,k⟩, hk⟩
    let a := (index e c i).invFun ⟨k,hk⟩
    have ha : (index e c i).toFun a = ⟨k,hk⟩ := (index e c i).right_inv _
    apply Subtype.ext
    change (c a.val, ((index e c (c a.val)).toFun ⟨a.val,rfl⟩).val) = (i,k)
    generalize a = b at *
    obtain ⟨x,hx⟩ := b
    subst i
    exact congrArg (fun z => (c x, z.val)) ha

/-- The count associated to one seven-tuple, with all labels fixed. -/
noncomputable def Wcount (m : Color → Nat) := count (wheel (@color m))

theorem count_of_sizes (e : Enumeration V) (c : V → Color) :
    count (wheel c) = Wcount (sizes e c) :=
  count_bijection (rename (byColor e c) (fun _ => rfl))

theorem fixed_pair_sizes (e : Enumeration V) (pairs : Enumeration (Pair V))
    (cs : Enumeration (V → Color)) :
    pairs.items.length = (cs.items.map (fun c => Wcount (sizes e c))).sum := by
  rw [wheel_count e.items e.all pairs cs]
  simp only [count_of_sizes e]

private def permute (m : Color → Nat) (p : Bijection Color Color) :
    Bijection (Label (m ∘ p.toFun)) (Label m) where
  toFun a := ⟨(p.toFun a.val.1, a.val.2), a.property⟩
  invFun a := ⟨(p.invFun a.val.1, a.val.2), by
    change a.val.2 < m (p.toFun (p.invFun a.val.1))
    rw [p.right_inv]
    exact a.property⟩
  left_inv a := Subtype.ext (congrArg (fun i => (i,a.val.2)) (p.left_inv _))
  right_inv a := Subtype.ext (congrArg (fun i => (i,a.val.2)) (p.right_inv _))

/-- Read the six rim sizes starting at a chosen offset, in either direction.
The center and the canonical wheel count stay fixed. -/
theorem dihedral (m : Color → Nat) (r : Fin 6) (reflect : Bool) :
    Wcount (m ∘ recolor r reflect) = Wcount m := by
  let d := @color (m ∘ recolor r reflect)
  calc
    Wcount (m ∘ recolor r reflect) =
        count (wheel (recolor r reflect ∘ d)) := count_bijection (symmetry r reflect d)
    _ = Wcount m := count_bijection
      (rename (permute m (permutation r reflect)) (fun _ => rfl))

end T21.GroupSizes
