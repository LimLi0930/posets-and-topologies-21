import GroupSizes

/-!
# Disconnected optional graphs

When the center and every second rim group are empty, the wheel has three
independent bidirected cliques. Each one carries a labeled partial order.
-/

namespace T21.Disjoint

open T21.Pivot T21.General T21.GroupSizes T21.Rotation
open T21.Colors (Color)

variable {V W : Type} {R : Rel V} {S : Rel W}

def union (R : Rel V) (S : Rel W) : Rel (V ⊕ W)
  | .inl x, .inl y => R x y
  | .inr x, .inr y => S x y
  | _, _ => False

def left (p : Selection (union R S)) : Selection R :=
  ⟨fun x y => p.val (.inl x) (.inl y), {
    sub _ _ := p.property.sub _ _
    asymm _ _ := p.property.asymm _ _
    close _ _ _ := p.property.close _ _ _ }⟩

def right (p : Selection (union R S)) : Selection S :=
  ⟨fun x y => p.val (.inr x) (.inr y), {
    sub _ _ := p.property.sub _ _
    asymm _ _ := p.property.asymm _ _
    close _ _ _ := p.property.close _ _ _ }⟩

def join (p : Selection R) (q : Selection S) : Selection (union R S) :=
  ⟨union p.val q.val, {
    sub := by
      rintro (x|x) (y|y)
      · exact p.property.sub x y
      · exact id
      · exact id
      · exact q.property.sub x y
    asymm := by
      rintro (x|x) (y|y)
      · exact p.property.asymm x y
      · exact fun h _ => h
      · exact fun h _ => h
      · exact q.property.asymm x y
    close := by
      rintro (x|x) (y|y) (z|z) a b e
      · exact p.property.close _ _ _ a b e
      · exact False.elim b
      · exact False.elim a
      · exact False.elim a
      · exact False.elim a
      · exact False.elim a
      · exact False.elim b
      · exact q.property.close _ _ _ a b e }⟩

/-- Restriction to two disjoint subgraphs is invertible. -/
def separate (R : Rel V) (S : Rel W) :
    Bijection (Selection (union R S)) ((_ : Selection R) × Selection S) where
  toFun p := ⟨left p, right p⟩
  invFun a := join a.fst a.snd
  left_inv p := by
    apply Subtype.ext
    funext x y
    apply propext
    cases x <;> cases y
    · exact Iff.rfl
    · exact ⟨False.elim, p.property.sub _ _⟩
    · exact ⟨False.elim, p.property.sub _ _⟩
    · exact Iff.rfl
  right_inv _ := rfl

theorem union_count (r : Enumeration (Selection R)) (s : Enumeration (Selection S)) :
    count (union R S) = count R * count S := by
  let pairs := r.sigma (fun _ => s)
  rw [count_eq (Enumeration.transport (separate R S) pairs), count_eq r, count_eq s]
  change (pairs.items.map _).length = _
  rw [List.length_map, Enumeration.sigma_size]
  change (r.items.map (Function.const _ s.items.length)).sum = _
  rw [List.map_const, List.sum_replicate_nat]

/-- The two alternating triples of rim groups, in the order of wheel.md. -/
def even (a b c : Nat) (i : Color) : Nat :=
  if i = 1 then a else if i = 3 then b else if i = 5 then c else 0

def odd (a b c : Nat) (i : Color) : Nat :=
  if i = 2 then a else if i = 4 then b else if i = 6 then c else 0

private abbrev Parts (a b c : Nat) := Fin a ⊕ Fin b ⊕ Fin c

private def paint {a b c : Nat} : Parts a b c → Color
  | .inl _ => 1
  | .inr (.inl _) => 3
  | .inr (.inr _) => 5

private def pack {a b c : Nat} : Parts a b c → Label (even a b c)
  | .inl x => ⟨(1,x.val), x.isLt⟩
  | .inr (.inl x) => ⟨(3,x.val), x.isLt⟩
  | .inr (.inr x) => ⟨(5,x.val), x.isLt⟩

private def unpack {a b c : Nat} (x : Label (even a b c)) : Parts a b c := by
  obtain ⟨⟨i,j⟩,h⟩ := x
  change j < even a b c i at h
  by_cases e₁ : i = 1
  · exact .inl ⟨j, by simpa [e₁, even] using h⟩
  by_cases e₃ : i = 3
  · exact .inr (.inl ⟨j, by simpa [e₃, even] using h⟩)
  by_cases e₅ : i = 5
  · exact .inr (.inr ⟨j, by simpa [e₅, even] using h⟩)
  simp [even,e₁,e₃,e₅] at h

private def packing (a b c : Nat) : Bijection (Parts a b c) (Label (even a b c)) where
  toFun := pack
  invFun := unpack
  left_inv := by rintro (x | (x | x)) <;> rfl
  right_inv := by
    rintro ⟨⟨i,j⟩,h⟩
    change j < even a b c i at h
    by_cases e₁ : i = 1
    · subst i; rfl
    by_cases e₃ : i = 3
    · subst i; rfl
    by_cases e₅ : i = 5
    · subst i; rfl
    simp [even,e₁,e₃,e₅] at h

private theorem independent (a b c : Nat) :
    wheel (@paint a b c) =
      union (offDiagonal (Fin a)) (union (offDiagonal (Fin b)) (offDiagonal (Fin c))) := by
  funext x y
  have n13 : ¬wheelArc 1 3 := by decide
  have n15 : ¬wheelArc 1 5 := by decide
  have n31 : ¬wheelArc 3 1 := by decide
  have n35 : ¬wheelArc 3 5 := by decide
  have n51 : ¬wheelArc 5 1 := by decide
  have n53 : ¬wheelArc 5 3 := by decide
  have refl (i : Color) : wheelArc i i := .inl rfl
  rcases x with (x | (x | x)) <;> rcases y with (y | (y | y)) <;>
    simp [wheel,paint,union,offDiagonal,n13,n15,n31,n35,n51,n53,refl]

theorem even_count (a b c : Nat) :
    Wcount (even a b c) = posets a * posets b * posets c := by
  have h : count (wheel (@paint a b c)) = Wcount (even a b c) := by
    apply count_bijection
    apply GroupSizes.rename (packing a b c)
    rintro (x | (x | x)) <;> rfl
  have finite (k : Nat) : Nonempty (Enumeration (Selection (offDiagonal (Fin k)))) :=
    Enumeration.selections (List.ofFn fun i => i)
      (fun i => List.mem_ofFn.mpr ⟨i,rfl⟩) _
  obtain ⟨ea⟩ := finite a
  obtain ⟨eb⟩ := finite b
  obtain ⟨ec⟩ := finite c
  let bc := Enumeration.transport (separate _ _) (eb.sigma (fun _ => ec))
  rw [← h, independent, union_count ea bc, union_count eb ec, ← posets_count,
    ← posets_count, ← posets_count, Nat.mul_assoc]

theorem odd_count (a b c : Nat) :
    Wcount (odd a b c) = posets a * posets b * posets c := by
  have eq : odd a b c = even a b c ∘ recolor 5 false := by
    funext i
    have cases : ∀ j : Color, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by
      decide
    rcases cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [eq, dihedral, even_count]

end T21.Disjoint
