import General

/-!
# Seven colors for a fixed ordered incomparable pair

On the labels Bool ⊕ V the two left labels are distinguished. A right
label has two signs recording how it compares with them. The seven possible
pairs of signs determine the allowed and forced relations on V. The graph
in this file is the optional graph before the cut reversal in wheel.md.
-/

namespace T21.Colors

open T21.Pivot T21.General

variable {V : Type}

/-- Color 0 is the center. Colors 1 to 6 are the rim labels z₀ to z₅. -/
abbrev Color := Fin 7

/-- A negative coordinate means the vertex lies below the distinguished label. -/
def sign : Color → Bool → Int
  | 1, _ => -1
  | 2, false => -1
  | 3, true => 1
  | 4, _ => 1
  | 5, false => 1
  | 6, true => -1
  | _, _ => 0

abbrev below (u : Color) (i : Bool) := sign u i = -1
abbrev above (u : Color) (i : Bool) := sign u i = 1

theorem separated : ∀ u : Color, ∀ i j, below u i → above u j → False := by decide

theorem color_ext : ∀ u v : Color, (∀ i, below u i ↔ below v i) →
    (∀ i, above u i ↔ above v i) → u = v := by decide

abbrev allowed (u v : Color) :=
  ∀ i, (below v i → below u i) ∧ (above u i → above v i)

abbrev forced (u v : Color) := ∃ i, below u i ∧ above v i

/-- The forced comparisons are exactly those which go through one of the pair. -/
def interval (c : V → Color) : Interval V where
  S x y := allowed (c x) (c y)
  F x y := forced (c x) (c y)
  refl _ _ := ⟨id, id⟩
  trans _ _ _ h g i := ⟨fun a => (h i).1 ((g i).1 a), fun a => (g i).2 ((h i).2 a)⟩
  sub := by
    intro x y h i
    obtain ⟨j,hx,hy⟩ := h
    exact ⟨fun a => False.elim (separated _ i j a hy),
      fun a => False.elim (separated _ j i hx a)⟩
  irrel _ h := by
    obtain ⟨i,hx,hy⟩ := h
    exact separated _ i i hx hy
  absorbL _ _ _ h g := by
    obtain ⟨i,a,b⟩ := g
    exact ⟨i, (h i).1 a, b⟩
  absorbR _ _ _ h g := by
    obtain ⟨i,a,b⟩ := h
    exact ⟨i, a, (g i).2 b⟩

/-- Each coordinate increases by zero or one along an optional arc. -/
abbrev arc (u v : Color) :=
  ∀ i, sign u i ≤ sign v i ∧ sign v i ≤ sign u i + 1

def graph (c : V → Color) : Rel V := fun x y => arc (c x) (c y) ∧ x ≠ y

theorem optional_eq (c : V → Color) : (interval c).optional = graph c := by
  have table : ∀ u v : Color, (allowed u v ∧ ¬forced u v) ↔ arc u v := by decide
  funext x y
  apply propext
  change (allowed (c x) (c y) ∧ ¬forced (c x) (c y) ∧ x ≠ y) ↔ _
  rw [← and_assoc, table]
  rfl

/-- Only equal colors give two directions. Otherwise the two colors must
meet at the center or be adjacent on the six-cycle. -/
theorem wheel : ∀ u v : Color,
    ((arc u v ∧ arc v u) ↔ u = v) ∧
    ((arc u v ∨ arc v u) ↔ u = v ∨ u = 0 ∨ v = 0 ∨
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u = 1 ∧ v = 6) ∨ (u = 6 ∧ v = 1)) := by decide

/-- The two fresh labels are incomparable with each other. -/
def Pair (V : Type) :=
  {p : Strict (Bool ⊕ V) // ∀ i j : Bool, ¬ p.lt (.inl i) (.inl j)}

private def encode (l₀ l₁ h₀ h₁ : Bool) : Color :=
  if l₀ then (if l₁ then 1 else 2)
  else if l₁ then 6
  else if h₀ then (if h₁ then 4 else 5)
  else if h₁ then 3 else 0

private theorem encode_spec (L H : Bool → Prop)
    (sep : ∀ i j, L i → H j → False) :
    ∃ u : Color, (∀ i, below u i ↔ L i) ∧ (∀ i, above u i ↔ H i) := by
  classical
  have check : ∀ l₀ l₁ h₀ h₁ : Bool,
      (l₀ = true ∨ l₁ = true → h₀ = false ∧ h₁ = false) →
      let u := encode l₀ l₁ h₀ h₁
      (below u false ↔ l₀ = true) ∧ (below u true ↔ l₁ = true) ∧
      (above u false ↔ h₀ = true) ∧ (above u true ↔ h₁ = true) := by decide
  have r := check (decide (L false)) (decide (L true)) (decide (H false)) (decide (H true))
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at r
  have t := r (by
    rintro (h | h)
    · exact ⟨sep false false h, sep false true h⟩
    · exact ⟨sep true false h, sep true true h⟩)
  exact ⟨_, (fun i => by cases i; exact t.1; exact t.2.1),
    (fun i => by cases i; exact t.2.2.1; exact t.2.2.2)⟩

private theorem coloring_exists (p : Pair V) (x : V) :
    ∃ u : Color, (∀ i, below u i ↔ p.val.lt (.inr x) (.inl i)) ∧
      (∀ i, above u i ↔ p.val.lt (.inl i) (.inr x)) :=
  encode_spec _ _ (fun i j h g => p.property j i (p.val.trans _ _ _ g h))

noncomputable def coloring (p : Pair V) (x : V) : Color :=
  Classical.choose (coloring_exists p x)

theorem below_iff (p : Pair V) (x : V) (i : Bool) :
    below (coloring p x) i ↔ p.val.lt (.inr x) (.inl i) :=
  (Classical.choose_spec (coloring_exists p x)).1 i

theorem above_iff (p : Pair V) (x : V) (i : Bool) :
    above (coloring p x) i ↔ p.val.lt (.inl i) (.inr x) :=
  (Classical.choose_spec (coloring_exists p x)).2 i

/-- Forget the two labels after recording their comparisons. -/
noncomputable def restrict (p : Pair V) : Order (interval (coloring p)) where
  edge x y := p.val.lt (.inr x) (.inr y)
  contains x y h := by
    obtain ⟨i,hx,hy⟩ := h
    exact p.val.trans _ _ _ ((below_iff p x i).mp hx) ((above_iff p y i).mp hy)
  allowed x y h i :=
    ⟨fun a => (below_iff p x i).mpr (p.val.trans _ _ _ h ((below_iff p y i).mp a)),
     fun a => (above_iff p y i).mpr (p.val.trans _ _ _ ((above_iff p x i).mp a) h)⟩
  irrefl x := p.val.irrefl (.inr x)
  trans _ _ _ := p.val.trans _ _ _

/-- Restore all comparisons from a coloring and a residual order. -/
def restore (c : V → Color) (p : Order (interval c)) : Pair V :=
  ⟨{
    lt
      | .inl _, .inl _ => False
      | .inl i, .inr y => above (c y) i
      | .inr x, .inl i => below (c x) i
      | .inr x, .inr y => p.edge x y
    irrefl := by
      intro a
      cases a with
      | inl _ => exact id
      | inr x => exact p.irrefl x
    trans := by
      intro a b d h g
      cases a <;> cases b <;> cases d
      · exact False.elim h
      · exact False.elim h
      · exact separated _ _ _ g h
      · exact (p.allowed _ _ g _).2 h
      · exact False.elim g
      · exact p.contains _ _ ⟨_, h, g⟩
      · exact (p.allowed _ _ h _).1 g
      · exact p.trans _ _ _ h g },
    fun _ _ => id⟩

theorem restore_restrict (p : Pair V) : restore (coloring p) (restrict p) = p := by
  apply Subtype.ext
  apply Strict.ext
  intro a b
  cases a <;> cases b
  · exact ⟨False.elim, p.property _ _⟩
  · exact above_iff _ _ _
  · exact below_iff _ _ _
  · exact Iff.rfl

theorem coloring_restore (c : V → Color) (p : Order (interval c)) :
    coloring (restore c p) = c := by
  funext x
  exact color_ext _ _ (below_iff _ x) (above_iff _ x)

private theorem restore_injective (c d : V → Color) (p : Order (interval c))
    (q : Order (interval d)) (e : restore c p = restore d q) :
    (⟨c,p⟩ : Σ t, Order (interval t)) = ⟨d,q⟩ := by
  have cd : c = d := (coloring_restore c p).symm.trans
    ((congrArg coloring e).trans (coloring_restore d q))
  subst d
  have pq : p = q := by
    apply Order.ext
    intro x y
    exact iff_of_eq (congrArg (fun a : Pair V => a.val.lt (.inr x) (.inr y)) e)
  rw [pq]

/-- Partition the strict orders with our fixed pair by their coloring. -/
noncomputable def fixed_pair_orders (V : Type) :
    Bijection (Pair V) (Σ c : V → Color, Order (interval c)) where
  toFun p := ⟨coloring p, restrict p⟩
  invFun p := restore p.1 p.2
  left_inv := restore_restrict
  right_inv p := restore_injective _ _ _ _ (restore_restrict (restore p.1 p.2))

/-- A fixed incomparable pair reduces to the seven-color optional graph. -/
noncomputable def fixed_pair (V : Type) :
    Bijection (Pair V) (Σ c : V → Color, Selection (graph c)) where
  toFun p := ⟨coloring p, select (optional_eq _) (restrict p)⟩
  invFun p := restore p.1 (complete (optional_eq _) p.2)
  left_inv p := by
    rw [complete_select, restore_restrict]
  right_inv p := by
    let conv : (Σ c : V → Color, Order (interval c)) → (Σ c : V → Color, Selection (graph c)) :=
      fun t => ⟨t.1, select (optional_eq _) t.2⟩
    have h := congrArg conv ((fixed_pair_orders V).right_inv ⟨p.1, complete (optional_eq _) p.2⟩)
    exact h.trans (congrArg (fun t => (⟨p.1,t⟩ : Σ c : V → Color, Selection (graph c)))
      (select_complete (optional_eq _) p.2))

/-- Sum over labeled colorings, before grouping them by their seven class sizes. -/
theorem fixed_pair_count (xs : List V) (cover : ∀ x, x ∈ xs)
    (pairs : Enumeration (Pair V)) (cs : Enumeration (V → Color)) :
    pairs.items.length = (cs.items.map (fun c => count (graph c))).sum := by
  let ys := fun c => Classical.choice (Enumeration.selections xs cover (graph c))
  rw [Enumeration.same_size pairs (Enumeration.transport (fixed_pair V) (cs.sigma ys))]
  change ((cs.sigma ys).items.map _).length = _
  rw [List.length_map, Enumeration.sigma_size]
  have eq : (fun c => (ys c).items.length) = (fun c => count (graph c)) :=
    funext fun c => (count_eq (ys c)).symm
  rw [eq]

end T21.Colors
