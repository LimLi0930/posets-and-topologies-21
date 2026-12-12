import Symmetry

/-!
# Checking a shared certificate modulo changes of labels

A reference contains the child position and both directions of a proposed
permutation. The checker verifies that they are inverses and tests every
entry of the relabeled matrix. The child indices are relative to the suffix
strictly after the current row. All references are checked in branch order.
-/
namespace T21.SymReplay
open T21.VerifiedCounts T21.Symmetry T21.Pivot

structure Ref where
  key : Nat
  forward : Nat
  backward : Nat

structure Node where
  n : Nat
  graph : Graph n
  value : Nat
  refs : List Ref

private def every : (n : Nat) → (Labels n → Bool) → Bool
  | 0, _ => true
  | n+1, p => p none && every n (fun i => p (some i))

private theorem every_ok (n : Nat) (p : Labels n → Bool) :
    every n p = true ↔ ∀ i, p i = true := by
  induction n with
  | zero =>
    exact ⟨fun _ i => Empty.elim i, fun _ => rfl⟩
  | succ n ih =>
    rw [every, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨z,s⟩ i
      cases i with
      | none => exact z
      | some i => exact s i
    · exact fun h => ⟨h none, fun i => h (some i)⟩


def index : (n : Nat) → Labels n → Nat
  | 0, x => Empty.elim x
  | n+1, x => x.elim 0 (fun i => index n i + 1)

private theorem index_inj (n : Nat) (i j : Labels n)
    (h : index n i = index n j) : i = j := by
  induction n with
  | zero => exact Empty.elim i
  | succ n ih =>
    cases i <;> cases j <;> simp [index] at h ⊢
    exact congrArg some (ih _ _ h)

/-- A base-eight digit at each label encodes its image. The
two inverse checks ensure that the decoded maps really are bijections. -/
private def decode : (n : Nat) → Nat → Option (Labels n)
  | 0, _ => none
  | _+1, 0 => some none
  | n+1, j+1 => (decode n j).map some

private def act (n p : Nat) (i : Labels n) : Labels n :=
  (decode n ((p >>> (3 * index n i)) &&& 7)).getD i

private def inverse (n p q : Nat) :=
  every n (fun i => index n (act n q (act n p i)) == index n i)

private theorem inverse_ok {n p q : Nat} (h : inverse n p q = true) (i : Labels n) :
    act n q (act n p i) = i :=
  index_inj n _ _ (beq_iff_eq.mp ((every_ok _ _).mp h i))

def matchesRef {n : Nat} (g : Graph n) (x : Node) (r : Ref) : Bool :=
  if h : x.n = n then
    let a : Graph n := h ▸ x.graph
    let f := act n r.forward
    inverse n r.forward r.backward && inverse n r.backward r.forward &&
      every n (fun i => every n (fun j => a i j == g (f i) (f j)))
  else false

private theorem matches_ok {n : Nat} {g : Graph n} {x : Node} {r : Ref}
    (h : matchesRef g x r = true) (ok : Admissible g) :
    Admissible x.graph ∧ solve n g = solve x.n x.graph := by
  obtain ⟨k,a,v,rs⟩ := x
  by_cases e : k = n
  · subst k
    simp only [matchesRef, ↓reduceDIte, Bool.and_eq_true, every_ok, beq_iff_eq] at h
    let f : Bijection (Labels n) (Labels n) :=
      ⟨act n r.forward, act n r.backward, inverse_ok h.1.1, inverse_ok h.1.2⟩
    exact T21.Symmetry.rename f h.2 ok
  · simp [matchesRef, e] at h

def total {n : Nat} (rest : List Node) : List (Graph n) → List Ref → Option Nat
  | [], [] => some 0
  | g :: gs, r :: rs =>
    match rest[r.key]?, total rest gs rs with
    | some x, some v => if matchesRef g x r then some (x.value + v) else none
    | _, _ => none
  | _, _ => none

def checkNode (rest : List Node) : Node → Bool
  | ⟨0, _, v, rs⟩ => v == 1 && rs.isEmpty
  | ⟨_+1, g, v, rs⟩ =>
    total rest ((branches g).map (cut g)) rs == some v

def check : List Node → Bool
  | [] => true
  | x :: xs => check xs && checkNode xs x

def Sound (xs : List Node) : Prop :=
  ∀ x ∈ xs, Admissible x.graph → solve x.n x.graph = x.value

private theorem total_ok {n : Nat} {rest : List Node} (ok : Sound rest)
    (gs : List (Graph n)) (rs : List Ref) (v : Nat) (h : total rest gs rs = some v)
    (a : ∀ g ∈ gs, Admissible g) : (gs.map (solve n)).sum = v := by
  induction gs generalizing rs v with
  | nil =>
    cases rs with
    | nil => exact Option.some.inj h
    | cons => contradiction
  | cons g gs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      rw [total] at h
      cases hr : rest[r.key]? with
      | none => simp [hr] at h
      | some x =>
        cases ht : total rest gs rs with
        | none => simp [hr, ht] at h
        | some t =>
          by_cases he : matchesRef g x r = true
          · simp [hr, ht, he] at h
            have restOK := fun y hy => a y (List.mem_cons_of_mem g hy)
            obtain ⟨hx,eq⟩ := matches_ok he (a g List.mem_cons_self)
            rw [List.map_cons, List.sum_cons, ih rs t ht restOK, eq,
              ok x (List.mem_of_getElem? hr) hx, h]
          · simp [hr, ht, he] at h

private theorem checkNode_ok {rest : List Node} (ok : Sound rest) (x : Node)
    (h : checkNode rest x = true) (a : Admissible x.graph) : solve x.n x.graph = x.value := by
  obtain ⟨n,g,v,rs⟩ := x
  cases n with
  | zero => exact (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1).symm
  | succ n =>
    have t : total rest ((branches g).map (cut g)) rs = some v := beq_iff_eq.mp h
    have e := total_ok ok _ _ _ t (by
      intro w hw
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw
      exact admissible_cut a c hc)
    rw [List.map_map] at e
    exact e

theorem check_sound (xs : List Node) (h : check xs = true) : Sound xs := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    obtain ⟨ht,hy⟩ := Bool.and_eq_true_iff.mp h
    have ok := ih ht
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact checkNode_ok ok _ hy
    · exact ok x hx

def root (n v : Nat) (rs : List Ref) : Node := ⟨n, fun _ _ => true, v, rs⟩

theorem posets_checked (n v : Nat) (rs : List Ref) (xs : List Node)
    (h : check (root n v rs :: xs) = true) : T21.General.posets n = v := by
  have ok : Admissible (n := n) (fun _ _ => true) := by
    refine ⟨T21.General.unrestricted _, ?_⟩
    rw [T21.General.unrestricted_optional]
    funext i j
    simp [T21.General.offDiagonal, arcs]
  exact (compute_correct n).trans (check_sound _ h _ List.mem_cons_self ok)

/-- A row-major bit matrix, including diagonal entries. -/
def node (n bits value : Nat) (rs : List Ref) : Node :=
  ⟨n, fun i j => bits.testBit (n * index n i + index n j), value, rs⟩

end T21.SymReplay
