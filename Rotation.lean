import Colors

/-!
# Directed cuts and the orientation of the wheel

Reversing a directed cut also complements the choice of every crossing
arc. The argument uses only the three fields of Pivot.Valid. In particular
the bijection does not rely on the implementation of the graph counter.
-/

namespace T21.Rotation

open T21.Pivot
open T21.Colors (Color Pair)

variable {V : Type} {R S : Rel V} {b : V → Bool}

/-- In R, all arcs crossing the cut start on the true side. S reverses them. -/
structure Cut (b : V → Bool) (R S : Rel V) : Prop where
  inside : ∀ x y, b x = b y → (R x y ↔ S x y)
  across : ∀ x y, b x ≠ b y → (R x y ↔ S y x)
  source : ∀ x y, b x ≠ b y → R x y → b x = true ∧ b y = false

namespace Cut

theorem target (h : Cut b R S) (x y : V) (ne : b x ≠ b y) (e : S x y) :
    b x = false ∧ b y = true :=
  (h.source y x (Ne.symm ne) ((h.across y x (Ne.symm ne)).mpr e)).symm

theorem reverse (h : Cut b R S) : Cut (fun x => !(b x)) S R where
  inside x y e := (h.inside x y (by simpa using e)).symm
  across x y ne := (h.across y x (Ne.symm (by simpa using ne))).symm
  source x y ne e := by
    obtain ⟨hx,hy⟩ := h.target x y (by simpa using ne) e
    simp [hx,hy]

def turn (b : V → Bool) (R T : Rel V) : Rel V :=
  fun x y => if b x = b y then T x y else R y x ∧ ¬ T y x

theorem support (h : Cut b R S) (p : Selection R) (x y : V)
    (a : turn b R p.val x y) : S x y := by
  unfold turn at a
  split at a
  · exact (h.inside x y ‹_›).mp (p.property.sub x y a)
  · exact (h.across y x (Ne.symm ‹_›)).mp a.1

/-- A directed path in S crosses at most once. When it crosses, the
original closure rule excludes the one forbidden selection on that triangle. -/
def forward (h : Cut b R S) (p : Selection R) : Selection S :=
  ⟨turn b R p.val, {
    sub := h.support p
    asymm := by
      intro x y a d
      by_cases eq : b x = b y
      · rw [turn, if_pos eq] at a
        rw [turn, if_pos eq.symm] at d
        exact p.property.asymm _ _ a d
      · have f := h.target x y eq (h.support p x y a)
        have g := h.target y x (Ne.symm eq) (h.support p y x d)
        exact Bool.false_ne_true (f.1.symm.trans g.2)
    close := by
      intro x y z a d edge
      by_cases xy : b x = b y
      · rw [turn, if_pos xy] at a
        by_cases yz : b y = b z
        · have xz := xy.trans yz
          rw [turn, if_pos yz] at d
          rw [turn, if_pos xz]
          exact p.property.close _ _ _ a d ((h.inside _ _ xz).mpr edge)
        · have xz : b x ≠ b z := fun e => yz (xy.symm.trans e)
          rw [turn, if_neg yz] at d
          rw [turn, if_neg xz]
          exact ⟨(h.across _ _ (Ne.symm xz)).mpr edge,
            fun zx => d.2 (p.property.close _ _ _ zx a d.1)⟩
      · have yz : b y = b z := by
          by_cases e : b y = b z
          · exact e
          · have f := h.target x y xy (h.support p x y a)
            have g := h.target y z e (h.support p y z d)
            exact False.elim (Bool.false_ne_true (g.1.symm.trans f.2))
        have xz : b x ≠ b z := fun e => xy (e.trans yz.symm)
        rw [turn, if_neg xy] at a
        rw [turn, if_pos yz] at d
        rw [turn, if_neg xz]
        exact ⟨(h.across _ _ (Ne.symm xz)).mpr edge,
          fun zx => a.2 (p.property.close _ _ _ d zx a.1)⟩ }⟩

theorem undo (h : Cut b R S) (p : Selection R) :
    h.reverse.forward (h.forward p) = p := by
  apply Subtype.ext
  funext x y
  apply propext
  change turn (fun x => !(b x)) S (turn b R p.val) x y ↔ p.val x y
  by_cases eq : b x = b y
  · simp [turn, eq]
  · have ne : (!b x) ≠ (!b y) := by simpa using eq
    simp only [turn, if_neg ne, if_neg eq, if_neg (Ne.symm eq)]
    constructor
    · intro a
      have e := (h.across _ _ eq).mpr a.1
      by_cases f : p.val x y
      · exact f
      · exact False.elim (a.2 ⟨e,f⟩)
    · intro a
      exact ⟨(h.across _ _ eq).mp (p.property.sub _ _ a), fun f => f.2 a⟩

/-- Cut reversal and complementation are mutually inverse in the two directions. -/
def bijection (h : Cut b R S) : Bijection (Selection R) (Selection S) where
  toFun := h.forward
  invFun := h.reverse.forward
  left_inv := h.undo
  right_inv q := by
    have e := h.reverse.undo q
    apply Subtype.ext
    change turn b R (h.reverse.forward q).val = q.val
    have eq := congrArg Subtype.val e
    change turn (fun x => !(!(b x))) R (h.reverse.forward q).val = q.val at eq
    simpa using eq

end Cut

/-- Equality of the two counts follows from a bijection of selections. -/
theorem equal_counts (xs : List V) (cover : ∀ x, x ∈ xs)
    (f : Bijection (Selection R) (Selection S)) : count R = count S := by
  obtain ⟨e⟩ := Enumeration.selections xs cover S
  rw [count_eq (Enumeration.transport f e), count_eq e]
  exact List.length_map f.invFun

/-! ## The actual wheel orientation

Color 0 is the center, and color j+1 is rim group j. This is precisely the
orientation used in scalar.cpp. Within each color, loops are excluded only
after expanding the color to its labeled vertices.
-/

abbrev wheelArc (u v : Color) :=
  u = v ∨ u = 0 ∨ (v ≠ 0 ∧ u.val % 2 = 1 ∧
    (v.val - 1 = u.val % 6 ∨ v.val - 1 = (u.val + 4) % 6))

def wheel (c : V → Color) : Rel V := fun x y => wheelArc (c x) (c y) ∧ x ≠ y

/-- The three rim groups preceding the center are z₀, z₁ and z₅. -/
def front (u : Color) : Bool := decide (u = 1 ∨ u = 2 ∨ u = 6)

theorem wheel_cut (c : V → Color) : Cut (front ∘ c) (Colors.graph c) (wheel c) := by
  have inside : ∀ u v : Color, front u = front v →
      (Colors.arc u v ↔ wheelArc u v) := by decide
  have across : ∀ u v : Color, front u ≠ front v →
      (Colors.arc u v ↔ wheelArc v u) := by decide
  have source : ∀ u v : Color, front u ≠ front v → Colors.arc u v →
      front u = true ∧ front v = false := by decide
  exact {
    inside x y e := and_congr_left' (inside (c x) (c y) e)
    across x y ne := and_congr (across (c x) (c y) ne) ne_comm
    source x y ne a := source (c x) (c y) ne a.1 }

def rotate (c : V → Color) :
    Bijection (Selection (Colors.graph c)) (Selection (wheel c)) :=
  (wheel_cut c).bijection

theorem rotate_count (xs : List V) (cover : ∀ x, x ∈ xs) (c : V → Color) :
    count (Colors.graph c) = count (wheel c) :=
  equal_counts xs cover (rotate c)

theorem wheel_count (xs : List V) (cover : ∀ x, x ∈ xs)
    (pairs : Enumeration (Pair V)) (cs : Enumeration (V → Color)) :
    pairs.items.length = (cs.items.map (fun c => count (wheel c))).sum := by
  rw [Colors.fixed_pair_count xs cover pairs cs]
  simp only [rotate_count xs cover]

/-- The rotated graph is itself the optional graph of an interval. Its
only three-color directed paths go from the center across a rim edge. -/
def wheelInterval (c : V → Color) : Interval V where
  S x y := wheelArc (c x) (c y)
  F _ _ := False
  refl _ := .inl rfl
  trans x y z := (show ∀ u v w : Color, wheelArc u v → wheelArc v w → wheelArc u w
    by decide) (c x) (c y) (c z)
  sub _ _ := False.elim
  irrel _ := id
  absorbL _ _ _ _ := id
  absorbR _ _ _ h _ := h

theorem wheel_optional (c : V → Color) : (wheelInterval c).optional = wheel c := by
  funext x y
  simp [wheelInterval, Interval.optional, wheel]

theorem wheel_deletion (n : Nat) (c : Option (Fin n) → Color) :
    ∃ branches : Enumeration (Branch (wheel c)),
      count (wheel c) = (branches.items.map (fun q => count (remaining (wheel c) q))).sum := by
  have h := finite_deletion n (wheelInterval c)
  rw [wheel_optional] at h
  exact h

/-! ## The twelve symmetries of the rim -/

def opposite (R : Rel V) : Rel V := fun x y => R y x

def dual (t : Selection R) : Selection (opposite R) :=
  ⟨opposite t.val, {
    sub x y := t.property.sub y x
    asymm x y := t.property.asymm y x
    close x y z a d e := t.property.close z y x d a e }⟩

def duality (R : Rel V) : Bijection (Selection R) (Selection (opposite R)) where
  toFun := dual
  invFun t := dual t
  left_inv _ := rfl
  right_inv _ := rfl

/-- The rim index j goes to r+j or r-j modulo 6. -/
def recolor (r : Fin 6) (reflect : Bool) (u : Color) : Color :=
  if u = 0 then 0 else
    ⟨1 + (r.val + (if reflect then 5 else 1) * (u.val - 1)) % 6, by omega⟩

def inverseOffset (r : Fin 6) (reflect : Bool) : Fin 6 :=
  if reflect then r else ⟨(6-r.val) % 6, by omega⟩

def permutation (r : Fin 6) (reflect : Bool) : Bijection Color Color where
  toFun := recolor r reflect
  invFun := recolor (inverseOffset r reflect) reflect
  left_inv := (show ∀ s m i, recolor (inverseOffset s m) m (recolor s m i) = i
    by decide) r reflect
  right_inv := (show ∀ s m i, recolor s m (recolor (inverseOffset s m) m i) = i
    by decide) r reflect

private def center (u : Color) : Bool := decide (u = 0)

set_option maxHeartbeats 2000000

private theorem preserve (r : Fin 6) (reflect : Bool) (c : V → Color)
    (even : r.val % 2 = 0) : wheel c = wheel (recolor r reflect ∘ c) := by
  have table : ∀ s : Fin 6, ∀ m u v, s.val % 2 = 0 →
      (wheelArc u v ↔ wheelArc (recolor s m u) (recolor s m v)) := by decide
  funext x y
  exact propext (and_congr_left' (table r reflect (c x) (c y) even))

/-- Odd offsets reverse the direction on the rim. Duality accounts
for that reversal if the center cut is also switched. -/
private theorem switch (r : Fin 6) (reflect : Bool) (c : V → Color)
    (odd : r.val % 2 ≠ 0) :
    Cut (center ∘ c) (wheel c) (opposite (wheel (recolor r reflect ∘ c))) := by
  have inside : ∀ s : Fin 6, ∀ m u v, s.val % 2 ≠ 0 → center u = center v →
      (wheelArc u v ↔ wheelArc (recolor s m v) (recolor s m u)) := by decide
  have across : ∀ s : Fin 6, ∀ m u v, center u ≠ center v →
      (wheelArc u v ↔ wheelArc (recolor s m u) (recolor s m v)) := by decide
  have source : ∀ u v, center u ≠ center v → wheelArc u v →
      center u = true ∧ center v = false := by decide
  exact {
    inside x y e := and_congr (inside r reflect (c x) (c y) odd e) ne_comm
    across x y ne := and_congr_left' (across r reflect (c x) (c y) ne)
    source x y ne a := source (c x) (c y) ne a.1 }

/-- All rotations and reflections of the rim preserve selections bijectively. -/
def symmetry (r : Fin 6) (reflect : Bool) (c : V → Color) :
    Bijection (Selection (wheel c)) (Selection (wheel (recolor r reflect ∘ c))) := by
  by_cases even : r.val % 2 = 0
  · rw [← preserve r reflect c even]
    exact ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  · let f := (switch r reflect c even).bijection
    let g := duality (wheel (recolor r reflect ∘ c))
    exact {
      toFun p := g.invFun (f.toFun p)
      invFun q := f.invFun (g.toFun q)
      left_inv p := by rw [g.right_inv, f.left_inv]
      right_inv q := by rw [f.right_inv, g.left_inv] }

theorem symmetry_count (xs : List V) (cover : ∀ x, x ∈ xs)
    (r : Fin 6) (reflect : Bool) (c : V → Color) :
    count (wheel c) = count (wheel (recolor r reflect ∘ c)) :=
  equal_counts xs cover (symmetry r reflect c)

end T21.Rotation
