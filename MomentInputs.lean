import Marked

/-!
# Small ideal moments checked by enumeration

Boolean matrices enumerate all binary relations, and Boolean vectors
enumerate all possible ideals. The two filters implement strict-order
validity and downward closure, respectively.
-/
namespace T21.MomentInputs

open T21.General T21.Pivot T21.Marked T21.FirstLayers T21.Subsets

variable {n : Nat} {V : Type}

def bits : Enumeration Bool where
  items := [false, true]
  unique := by simp
  all b := by cases b <;> simp

abbrev Mask (n : Nat) := Fin n → Bool
abbrev Matrix (n : Nat) := Fin n → Mask n

def masks (n : Nat) := vectors bits n
def matrices (n : Nat) := vectors (masks n) n

def valid (r : Matrix n) :=
  (∀ x, ¬ r x x = true) ∧
  (∀ x y z, r x y = true → r y z = true → r x z = true)

instance (r : Matrix n) : Decidable (valid r) := by unfold valid; infer_instance

def closed (r : Matrix n) (u : Mask n) :=
  ∀ x y, r x y = true → u y = true → u x = true

instance (r : Matrix n) (u : Mask n) : Decidable (closed r u) := by
  unfold closed
  infer_instance

def idealCount (r : Matrix n) :=
  ((masks n).items.filter fun u => decide (closed r u)).length

def evaluate (n k : Nat) : Nat :=
  (((matrices n).items.filter fun r => decide (valid r)).map
    fun r => idealCount r ^ k).sum

noncomputable def encode (n : Nat) :
    Bijection (Strict (Fin n)) {r : Matrix n // valid r} := by
  classical
  exact {
    toFun P := ⟨fun x y => decide (P.lt x y), by
      constructor
      · intro x; simp [P.irrefl]
      · intro x y z; simp only [decide_eq_true_eq]; exact P.trans _ _ _⟩
    invFun r := ⟨fun x y => r.val x y = true, r.property.1, r.property.2⟩
    left_inv P := Strict.ext (fun _ _ => Iff.of_eq decide_eq_true_eq)
    right_inv r := by
      apply Subtype.ext
      funext x y
      simp }

noncomputable def encodeIdeal (r : {r : Matrix n // valid r}) :
    Bijection (Ideal ((encode n).invFun r)) {u : Mask n // closed r.val u} := by
  classical
  exact {
    toFun d := ⟨fun x => decide (d.val x), by
      intro x y
      simp only [decide_eq_true_eq]
      exact d.property x y⟩
    invFun u := ⟨fun x => u.val x = true, u.property⟩
    left_inv d := by
      apply Subtype.ext
      funext x
      exact decide_eq_true_eq
    right_inv u := by
      apply Subtype.ext
      funext x
      simp }

theorem filter_eq (ys : List V) (p : V → Prop) [DecidablePred p] :
    Subsets.select ys p = ys.filter (fun x => decide (p x)) := by
  unfold Subsets.select
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp

theorem bare (e : Enumeration V) (p : V → Prop) [DecidablePred p] :
    (restrict e p).items.map Subtype.val = e.items.filter (fun x => decide (p x)) := by
  rw [← filter_eq]
  let ys := Subsets.select e.items p
  have h (l : List V) (u : ∀ x, x ∈ l → p x) :
      (l.attachWith p u).map Subtype.val = l := by
    induction l with
    | nil => rfl
    | cons _ _ ih =>
      rw [List.attachWith_cons, List.map_cons, ih]
  exact h ys _

theorem idealCount_eq (r : {r : Matrix n // valid r}) :
    (ideals ((encode n).invFun r)).items.length = idealCount r.val := by
  rw [Enumeration.same_size _ (Enumeration.transport (encodeIdeal r)
    (restrict (masks n) (closed r.val)))]
  change (List.map _ _).length = _
  rw [List.length_map, restrict_length, filter_eq]
  rfl

theorem evaluate_eq (n k : Nat) : moment n k = evaluate n k := by
  let es := restrict (matrices n) valid
  let os := Enumeration.transport (encode n) es
  let ds := Enumeration.sigma os (fun R => vectors (ideals R) k)
  rw [← moment_size, Enumeration.same_size (decorated n k) ds]
  unfold ds
  rw [Enumeration.sigma_size]
  simp only [vectors_size]
  unfold evaluate
  rw [← bare (matrices n) valid]
  change ((es.items.map (encode n).invFun).map _).sum = ((es.items.map Subtype.val).map _).sum
  simp only [List.map_map, Function.comp_def, idealCount_eq]

theorem zero : moment 0 21 = Arithmetic.g21 0 := by rw [evaluate_eq]; decide
theorem one : moment 1 20 = Arithmetic.g21 1 := by rw [evaluate_eq]; decide
theorem two : moment 2 19 = Arithmetic.g21 2 := by rw [evaluate_eq]; decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem three : moment 3 18 = Arithmetic.g21 3 := by rw [evaluate_eq]; decide

theorem small (m : Nat) (h : m ≤ 3) : moment m (21-m) = Arithmetic.g21 m := by
  have e : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases e with rfl | rfl | rfl | rfl
  · exact zero
  · exact one
  · exact two
  · exact three

theorem upper (k : Nat) (lo : 18 ≤ k) (hi : k ≤ 21) :
    moment (21-k) k = Arithmetic.g21 (21-k) := by
  have h := small (21-k) (by omega)
  rwa [show 21-(21-k) = k by omega] at h

end T21.MomentInputs
