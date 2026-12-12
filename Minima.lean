import Init

/-!
# The colored bijection for fixed labels

The local color transformations allow infinite point types and palettes. A color is a nonempty
predicate on the palette. Points already marked form a full-color antichain.
The distinguished label is represented by 'none', first in the palette and
then in the point type. No counting tables occur in this file.
-/
namespace T21.Minima

variable {V K : Type} {M : V → Prop}

private theorem dneg {p : Prop} : (¬¬p) ↔ p :=
  ⟨fun h => Classical.byContradiction h, fun a b => b a⟩

structure Colored (V K : Type) (M : V → Prop) where
  lt : V → V → Prop
  col : V → K → Prop
  irr : ∀ x, ¬lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  live : ∀ x, ∃ k, col x k
  decrease : ∀ {x y}, lt x y → ∀ k, col y k → col x k
  full : ∀ {x}, M x → ∀ k, col x k
  anti : ∀ {x y}, M x → M y → ¬lt x y

theorem Colored.same {P Q : Colored V K M}
    (hr : ∀ x y, P.lt x y ↔ Q.lt x y)
    (hc : ∀ x k, P.col x k ↔ Q.col x k) : P = Q := by
  have er : P.lt = Q.lt := funext fun x => funext fun y => propext (hr x y)
  have ec : P.col = Q.col := funext fun x => funext fun k => propext (hc x k)
  cases P; cases Q; cases er; cases ec; rfl

/- Across the cut, old comparisons go into U. New comparisons go out of U
exactly where the opposite comparison was absent. -/
def turn (R : V → V → Prop) (U : V → Prop) (x y : V) : Prop :=
  (U x ∧ U y ∧ R x y) ∨
  (¬U x ∧ ¬U y ∧ R x y) ∨
  (U x ∧ ¬U y ∧ ¬R y x)

theorem turn_irr {R : V → V → Prop} {U : V → Prop}
    (h : ∀ x, ¬R x x) (x : V) : ¬turn R U x x := by
  rintro (⟨_, _, a⟩ | ⟨_, _, a⟩ | ⟨a, b, _⟩)
  · exact h x a
  · exact h x a
  · exact b a

theorem turn_trans {R : V → V → Prop} {U : V → Prop}
    (tr : ∀ {x y z}, R x y → R y z → R x z) {x y z : V}
    (p : turn R U x y) (q : turn R U y z) : turn R U x z := by
  rcases p with ⟨a, b, h⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩ <;>
    rcases q with ⟨c, d, k⟩ | ⟨c, d, k⟩ | ⟨c, d, k⟩
  · exact .inl ⟨a, d, tr h k⟩
  · exact False.elim (c b)
  · exact .inr (.inr ⟨a, d, fun g => k (tr g h)⟩)
  · exact False.elim (b c)
  · exact .inr (.inl ⟨a, d, tr h k⟩)
  · exact False.elim (b c)
  · exact False.elim (b c)
  · exact .inr (.inr ⟨a, d, fun g => h (tr k g)⟩)
  · exact False.elim (b c)

theorem turn_back {R : V → V → Prop} {U : V → Prop}
    (closed : ∀ {x y}, R x y → U x → U y) (x y : V) :
    turn (turn R U) (fun t => ¬U t) x y ↔ R x y := by
  classical
  by_cases a : U x <;> by_cases b : U y
  · simp [turn, a, b]
  · have h : ¬R x y := fun p => b (closed p a)
    simp [turn, a, b, h]
  · simp [turn, a, b]
  · simp [turn, a, b]

def marked (M : V → Prop) : Option V → Prop
  | none => True
  | some x => M x

section Forward
variable (P : Colored V (Option K) M)

/-- D consists of precisely the singleton colors {none}. -/
def D (x : V) := ∀ k : K, ¬P.col x (some k)
/-- B consists of colors omitting none. The remaining class is A. -/
def B (x : V) := ¬P.col x none

theorem D_closed {x y : V} (p : P.lt x y) (a : D P x) : D P y :=
  fun k h => a k (P.decrease p (some k) h)

theorem B_closed {x y : V} (p : P.lt x y) (a : B P x) : B P y :=
  fun h => a (P.decrease p none h)

theorem disjoint {x : V} (a : D P x) (b : B P x) : False := by
  obtain ⟨_ | k, h⟩ := P.live x
  · exact b h
  · exact a k h

def promotedLT : Option V → Option V → Prop
  | none, none => False
  | some x, none => D P x
  | none, some y => B P y
  | some x, some y => turn P.lt (D P) x y

def promotedCol : Option V → K → Prop
  | none, _ => True
  | some x, k => D P x ∨ P.col x (some k)

theorem promotedTrans {x y z} (p : promotedLT P x y) (q : promotedLT P y z) :
    promotedLT P x z := by
  cases x <;> cases y <;> cases z
  · exact p
  · exact False.elim p
  · exact disjoint P q p
  · rcases q with ⟨a, _, _⟩ | ⟨_, _, h⟩ | ⟨a, _, _⟩
    · exact False.elim (disjoint P a p)
    · exact B_closed P h p
    · exact False.elim (disjoint P a p)
  · exact False.elim q
  · exact Or.inr (Or.inr ⟨p, fun d => disjoint P d q,
      fun h => disjoint P p (B_closed P h q)⟩)
  · rcases p with ⟨a, _, _⟩ | ⟨_, b, _⟩ | ⟨a, _, _⟩
    · exact a
    · exact False.elim (b q)
    · exact a
  · rename_i x y z
    exact turn_trans (R := P.lt) (U := D P) (x := x) (y := y) (z := z) P.trans p q

def promote [Nonempty K] : Colored (Option V) K (marked M) where
  lt := promotedLT P
  col := promotedCol P
  irr x := by
    cases x with
    | none => exact fun h => h
    | some x => exact turn_irr P.irr x
  trans := promotedTrans P
  live x := by
    classical
    obtain ⟨k⟩ := (inferInstance : Nonempty K)
    cases x with
    | none => exact ⟨k, trivial⟩
    | some x =>
      by_cases a : D P x
      · exact ⟨k, Or.inl a⟩
      · apply Classical.byContradiction
        intro f
        exact a (fun j h => f ⟨j, Or.inr h⟩)
  decrease := by
    intro x y h k q
    cases x <;> cases y
    · trivial
    · trivial
    · exact Or.inl h
    · rcases h with ⟨a, _, _⟩ | ⟨_, b, p⟩ | ⟨a, _, _⟩
      · exact Or.inl a
      · rcases q with d | v
        · exact False.elim (b d)
        · exact Or.inr (P.decrease p _ v)
      · exact Or.inl a
  full := by
    intro x h k
    cases x with
    | none => trivial
    | some x => exact Or.inr (P.full h _)
  anti := by
    intro x y a b h
    obtain ⟨k⟩ := (inferInstance : Nonempty K)
    cases x <;> cases y
    · exact h
    · exact h (P.full b none)
    · exact h k (P.full a (some k))
    · rcases h with ⟨_, _, p⟩ | ⟨_, _, p⟩ | ⟨d, _, _⟩
      · exact P.anti a b p
      · exact P.anti a b p
      · exact d k (P.full a (some k))
end Forward

section Inverse
variable (Q : Colored (Option V) K (marked M))

def below (x : V) := Q.lt (some x) none
def above (x : V) := Q.lt none (some x)
def restricted (x y : V) := Q.lt (some x) (some y)
def restoredCol : V → Option K → Prop
  | x, none => ¬above Q x
  | x, some k => ¬below Q x ∧ Q.col (some x) k

def restore : Colored V (Option K) M where
  lt := turn (restricted Q) (fun x => ¬below Q x)
  col := restoredCol Q
  irr x := turn_irr (fun y => Q.irr (some y)) x
  trans := turn_trans (R := restricted Q) (U := fun x => ¬below Q x)
    (fun p q => Q.trans p q)
  live x := by
    classical
    by_cases b : above Q x
    · obtain ⟨k, h⟩ := Q.live (some x)
      exact ⟨some k, fun a => Q.irr none (Q.trans b a), h⟩
    · exact ⟨none, b⟩
  decrease := by
    classical
    intro x y h k q
    cases k with
    | none =>
      intro b
      rcases h with ⟨_, _, p⟩ | ⟨d, _, _⟩ | ⟨_, d, f⟩
      · exact q (Q.trans b p)
      · exact d (fun a => Q.irr none (Q.trans b a))
      · exact d (fun a => f (Q.trans a b))
    | some k =>
      rcases q with ⟨b, c⟩
      rcases h with ⟨a, _, p⟩ | ⟨_, d, _⟩ | ⟨_, d, _⟩
      · exact ⟨a, Q.decrease p _ c⟩
      · exact False.elim (d b)
      · exact False.elim (d b)
  full := by
    intro x h k
    have a : marked M (some x) := h
    have b : marked M none := trivial
    cases k with
    | none => exact Q.anti b a
    | some k => exact ⟨Q.anti a b, Q.full a k⟩
  anti := by
    intro x y a b h
    have i : marked M (some x) := a
    have j : marked M (some y) := b
    have t : marked M none := trivial
    rcases h with ⟨_, _, p⟩ | ⟨_, _, p⟩ | ⟨_, d, _⟩
    · exact Q.anti i j p
    · exact Q.anti i j p
    · exact d (Q.anti j t)

theorem recoverD : D (restore Q) = below Q := by
  classical
  funext x
  apply propext
  constructor
  · intro h
    obtain ⟨k, c⟩ := Q.live (some x)
    exact Classical.byContradiction (fun a => h k ⟨a, c⟩)
  · exact fun h k p => p.1 h

theorem recoverB : B (restore Q) = above Q := by
  classical
  funext x
  apply propext
  exact dneg
end Inverse

theorem restore_promote [Nonempty K] (P : Colored V (Option K) M) :
    restore (promote P) = P := by
  classical
  apply Colored.same
  · exact fun x y => turn_back (R := P.lt) (U := D P) (D_closed P) x y
  · intro x k
    cases k with
    | none => exact dneg
    | some k =>
      change (¬D P x ∧ (D P x ∨ P.col x (some k))) ↔ P.col x (some k)
      exact ⟨fun h => h.2.resolve_left h.1, fun h => ⟨fun d => d k h, .inr h⟩⟩

theorem promote_restore [Nonempty K] (Q : Colored (Option V) K (marked M)) :
    promote (restore Q) = Q := by
  classical
  apply Colored.same
  · intro x y
    cases x <;> cases y
    · exact iff_of_false (fun h => h) (Q.irr none)
    · change B (restore Q) _ ↔ _
      rw [recoverB]; exact Iff.rfl
    · change D (restore Q) _ ↔ _
      rw [recoverD]; exact Iff.rfl
    · rename_i x y
      change turn (turn (restricted Q) (fun x => ¬below Q x)) (D (restore Q)) x y ↔ _
      rw [recoverD]
      have cl : ∀ {i j}, restricted Q i j → ¬below Q i → ¬below Q j :=
        fun h a b => a (Q.trans h b)
      have t := turn_back (R := restricted Q) (U := fun i => ¬below Q i) cl x y
      simp only [dneg] at t
      exact t
  · intro x k
    cases x with
    | none => exact iff_of_true trivial (Q.full (x := none) trivial k)
    | some x =>
      change (D (restore Q) x ∨ (¬below Q x ∧ Q.col (some x) k)) ↔ Q.col (some x) k
      rw [recoverD]
      constructor
      · rintro (d | ⟨_, p⟩)
        · exact Q.decrease d k (Q.full (x := none) trivial k)
        · exact p
      · intro c
        by_cases h : below Q x
        · exact .inl h
        · exact .inr ⟨h, c⟩

/-! ## Endpoints of the iteration -/

/-- The labels 'Sum.inr k' are precisely the minimal points. -/
structure ExactMinima (V K : Type) where
  lt : Sum V K → Sum V K → Prop
  irr : ∀ x, ¬lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  minimal : ∀ k x, ¬lt x (.inr k)
  other : ∀ v, ∃ y, lt y (.inl v)

/-- On a finite ground set, every other label has a prescribed minimum below
it. The list need only cover all *possible predecessors*, without any claim
of distinctness. Recursive calls use a strictly shorter list. -/
theorem has_minimum (S : ExactMinima V K) (xs : List V)
    (x : V) (cover : ∀ y, S.lt (.inl y) (.inl x) → y ∈ xs) :
    ∃ k, S.lt (.inr k) (.inl x) := by
  induction xs generalizing x with
  | nil =>
    obtain ⟨y | k, h⟩ := S.other x
    · exact False.elim (List.not_mem_nil (cover y h))
    · exact ⟨k, h⟩
  | cons a xs ih =>
    classical
    by_cases e : S.lt (.inl a) (.inl x)
    · have c : ∀ y, S.lt (.inl y) (.inl a) → y ∈ xs := by
        intro y h
        rcases List.mem_cons.mp (cover y (S.trans h e)) with heq | m
        · subst y
          exact False.elim (S.irr _ h)
        · exact m
      obtain ⟨k, h⟩ := ih a c
      exact ⟨k, S.trans h e⟩
    · apply ih x
      intro y h
      rcases List.mem_cons.mp (cover y h) with heq | m
      · subst y
        exact False.elim (e h)
      · exact m

/-- Reverse the order and record the prescribed maximal labels above a point
as its color. The list witnesses finiteness only. -/
def toColored (xs : List V) (allV : ∀ x, x ∈ xs)
    (S : ExactMinima V K) : Colored V K (fun _ => False) where
  lt x y := S.lt (.inl y) (.inl x)
  col x k := S.lt (.inr k) (.inl x)
  irr x := S.irr (.inl x)
  trans a b := S.trans b a
  live x := has_minimum S xs x (fun y _ => allV y)
  decrease a _ b := S.trans b a
  full a := False.elim a
  anti a := False.elim a

def joined (C : Colored V K (fun _ => False)) : Sum V K → Sum V K → Prop
  | .inl x, .inl y => C.lt y x
  | .inr k, .inl x => C.col x k
  | _, .inr _ => False

def fromColored (C : Colored V K (fun _ => False)) : ExactMinima V K where
  lt := joined C
  irr x := by
    cases x with
    | inl x => exact C.irr x
    | inr _ => exact fun h => h
  trans := by
    intro x y z h g
    cases x <;> cases y <;> cases z
    · exact C.trans g h
    · exact g
    · exact False.elim h
    · exact g
    · exact C.decrease g _ h
    · exact g
    · exact False.elim h
    · exact g
  minimal k x := by cases x <;> exact fun h => h
  other x := by
    obtain ⟨k,h⟩ := C.live x
    exact ⟨.inr k, h⟩

theorem joined_colored (xs : List V) (allV : ∀ x, x ∈ xs) (S : ExactMinima V K) :
    fromColored (toColored xs allV S) = S := by
  have he : (fromColored (toColored xs allV S)).lt = S.lt := by
    funext x y
    cases y with
    | inl _ => cases x <;> rfl
    | inr k =>
      apply propext
      exact iff_of_false ((fromColored (toColored xs allV S)).minimal k x) (S.minimal k x)
  generalize fromColored (toColored xs allV S) = T at he ⊢
  cases T; cases S; cases he; rfl

/-- Only the antichain constraint remains on the target order. -/
structure MarkedOrder (V : Type) (M : V → Prop) where
  lt : V → V → Prop
  irr : ∀ x, ¬lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  anti : ∀ {x y}, M x → M y → ¬lt x y

def eraseColor (C : Colored V Unit M) : MarkedOrder V M :=
  ⟨C.lt, C.irr, C.trans, C.anti⟩

def oneColor (S : MarkedOrder V M) : Colored V Unit M where
  lt := S.lt
  col _ _ := True
  irr := S.irr
  trans := S.trans
  live _ := ⟨(), trivial⟩
  decrease _ _ _ := trivial
  full _ _ := trivial
  anti := S.anti

theorem one_erase (C : Colored V Unit M) : oneColor (eraseColor C) = C := by
  apply Colored.same
  · exact fun _ _ => Iff.rfl
  · intro x k
    obtain ⟨j,h⟩ := C.live x
    cases j; cases k
    exact iff_of_true trivial h

/-! ## Bijection for every number of prescribed minima -/

/-- Explicit maps and their two inverse laws. -/
structure Bijection (X Y : Type) where
  toFun : X → Y
  invFun : Y → X
  leftInv : ∀ x, invFun (toFun x) = x
  rightInv : ∀ y, toFun (invFun y) = y

def Bijection.follow {X Y Z : Type} (f : Bijection X Y) (g : Bijection Y Z) :
    Bijection X Z where
  toFun x := g.toFun (f.toFun x)
  invFun z := f.invFun (g.invFun z)
  leftInv x := by rw [g.leftInv, f.leftInv]
  rightInv z := by rw [f.rightInv, g.rightInv]

/-- 'Slots V n' is V with n fresh, distinct labels. -/
def Slots (V : Type) : Nat → Type
  | 0 => V
  | n+1 => Option (Slots V n)

def fresh (V : Type) : (n : Nat) → Slots V n → Prop
  | 0 => fun _ => False
  | n+1 => marked (fresh V n)

theorem palette_nonempty (n : Nat) : Nonempty (Slots Unit n) := by
  cases n with
  | zero => exact ⟨()⟩
  | succ n => exact ⟨(none : Option (Slots Unit n))⟩

def oneStep (V K : Type) (M : V → Prop) [Nonempty K] :
    Bijection (Colored V (Option K) M) (Colored (Option V) K (marked M)) :=
  ⟨fun p => promote p, fun q => restore q, fun p => restore_promote p, fun q => promote_restore q⟩

def expand (V : Type) (m n : Nat) :
    Bijection (Colored (Slots V m) (Slots Unit n) (fresh V m))
      (MarkedOrder (Slots V (m+n)) (fresh V (m+n))) := by
  induction n generalizing m with
  | zero =>
    exact ⟨eraseColor, oneColor, one_erase, fun _ => rfl⟩
  | succ n ih =>
    haveI : Nonempty (Slots Unit n) := palette_nonempty n
    rw [← Nat.add_assoc, Nat.add_right_comm m n 1]
    exact (oneStep (Slots V m) (Slots Unit n) (fresh V m)).follow (ih (m+1))

/-- Fixed-label bijection. For any finite V and n ≥ 0, the source has
|V| + n + 1 points and exactly the n + 1 designated minima. The target has
|V| + n points and its n new labels form an antichain. The enumeration of
V is used only to prove every color is nonempty. -/
def fixedLabels (V : Type) (xs : List V) (allV : ∀ x, x ∈ xs) (n : Nat) :
    Bijection (ExactMinima V (Slots Unit n))
      (MarkedOrder (Slots V n) (fresh V n)) := by
  have first : Bijection (ExactMinima V (Slots Unit n))
      (Colored V (Slots Unit n) (fun _ => False)) :=
    ⟨toColored xs allV, fromColored, joined_colored xs allV, fun _ => rfl⟩
  have rest := expand V 0 n
  rw [Nat.zero_add] at rest
  exact first.follow rest

end T21.Minima
