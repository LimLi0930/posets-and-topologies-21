import VerifiedCounts

/-!
# Checking shared deletion subproblems

A certificate lists parents before their children. Each reference is a
zero-based index into the suffix strictly after the current node. Reusing
a child is permitted, and each occurrence contributes once. All graph
entries are checked directly, including the otherwise unused diagonal.

The checker generates every branch itself. A caller supplies only the
reference for each branch, in generation order, and the proposed totals.
-/
namespace T21.Replay
open T21.VerifiedCounts

structure Node where
  n : Nat
  graph : Graph n
  value : Nat
  refs : List Nat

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

/-- Check both the size and the full labeled adjacency matrix. -/
def sameGraph {n : Nat} (g : Graph n) (x : Node) : Bool :=
  if h : x.n = n then
    let a : Graph n := h ▸ x.graph
    every n (fun i => every n (fun j => a i j == g i j))
  else false

private theorem sameGraph_ok {n : Nat} {g : Graph n} {x : Node}
    (h : sameGraph g x = true) : solve x.n x.graph = solve n g := by
  obtain ⟨k,a,v,rs⟩ := x
  by_cases e : k = n
  · subst k
    have eq : a = g := by
      simp only [sameGraph, ↓reduceDIte, every_ok, beq_iff_eq] at h
      exact funext fun i => funext (h i)
    rw [eq]
  · simp [sameGraph, e] at h

/-- Match the child list against references exactly. Missing or extra
references and out-of-range indices all return failure. -/
def total {n : Nat} (rest : List Node) : List (Graph n) → List Nat → Option Nat
  | [], [] => some 0
  | g :: gs, r :: rs =>
    match rest[r]?, total rest gs rs with
    | some x, some v => if sameGraph g x then some (x.value + v) else none
    | _, _ => none
  | _, _ => none

def checkNode (rest : List Node) : Node → Bool
  | ⟨0, _, v, rs⟩ => v == 1 && rs.isEmpty
  | ⟨_+1, g, v, rs⟩ =>
    total rest ((branches g).map (cut g)) rs == some v

/-- Every reference points strictly forward in the list, so cycles are impossible. -/
def check : List Node → Bool
  | [] => true
  | x :: xs => check xs && checkNode xs x

def Sound (xs : List Node) : Prop :=
  ∀ x ∈ xs, solve x.n x.graph = x.value

private theorem total_ok {n : Nat} {rest : List Node} (ok : Sound rest)
    (gs : List (Graph n)) (rs : List Nat) (v : Nat) (h : total rest gs rs = some v) :
    (gs.map (solve n)).sum = v := by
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
      cases hr : rest[r]? with
      | none => simp [hr] at h
      | some x =>
        cases ht : total rest gs rs with
        | none => simp [hr, ht] at h
        | some t =>
          by_cases he : sameGraph g x = true
          · simp [hr, ht, he] at h
            rw [List.map_cons, List.sum_cons, ih rs t ht, ← sameGraph_ok he,
              ok x (List.mem_of_getElem? hr), h]
          · simp [hr, ht, he] at h

private theorem checkNode_ok {rest : List Node} (ok : Sound rest) (x : Node)
    (h : checkNode rest x = true) : solve x.n x.graph = x.value := by
  obtain ⟨n,g,v,rs⟩ := x
  cases n with
  | zero => exact (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1).symm
  | succ n =>
    have t : total rest ((branches g).map (cut g)) rs = some v := beq_iff_eq.mp h
    have e := total_ok ok _ _ _ t
    rw [List.map_map] at e
    exact e

/-- Every node of an accepted certificate computes the true recursive
value for its own graph. There is no assumed correctness of a cache. -/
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

/-- Bind a certificate to the requested graph and total at the first node. -/
def accepts {n : Nat} (g : Graph n) (v : Nat) : List Node → Bool
  | [] => false
  | x :: xs => sameGraph g x && x.value == v && check (x :: xs)

theorem accepts_sound {n : Nat} {g : Graph n} {v : Nat} {xs : List Node}
    (h : accepts g v xs = true) : solve n g = v := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    simp only [accepts, Bool.and_eq_true, beq_iff_eq] at h
    rw [← sameGraph_ok h.1.1, check_sound _ h.2 x List.mem_cons_self, h.1.2]

theorem posets_of_accepts (n v : Nat) (xs : List Node)
    (h : accepts (n := n) (fun _ _ => true) v xs = true) :
    T21.General.posets n = v :=
  (compute_correct n).trans (accepts_sound h)

/-- For a graph arising from an interval the certified result counts selections. -/
theorem count_of_accepts {n : Nat} {g : Graph n} {v : Nat} {xs : List Node}
    (b : T21.Pivot.Interval (Labels n)) (hb : b.optional = arcs g)
    (h : accepts g v xs = true) : T21.Pivot.count b.optional = v := by
  rw [hb, solve_correct n g b hb, accepts_sound h]

namespace Sample

/-- On the two vertices, set the forward and reverse arcs separately. -/
private def pair (f r : Bool) : Graph 2 :=
  fun i j => i.elim (j.elim true (fun _ => f)) (fun _ => j.elim r (fun _ => true))

/-- Seven nodes suffice. The four two-vertex graphs are shared among
nine branches, and all four point at the same single-vertex graph. -/
def table (rs : List Nat) (leaf : Nat := 1) : List Node :=
  [⟨3, fun _ _ => true, 19, rs⟩,
   ⟨2, pair true true, 3, [3,3,3]⟩,
   ⟨2, pair false true, 2, [2,2]⟩,
   ⟨2, pair true false, 2, [1,1]⟩,
   ⟨2, pair false false, 1, [0]⟩,
   ⟨1, fun _ _ => true, 1, [0]⟩,
   ⟨0, fun _ _ => true, leaf, []⟩]

def refs : List Nat := [0,1,2,2,0,3,1,3,0]

theorem accepted : accepts (n := 3) (fun _ _ => true) 19 (table refs) = true := by
  decide +kernel

theorem posets_three : T21.General.posets 3 = 19 :=
  posets_of_accepts _ _ _ accepted

/-- The wrong orientation has the same total, so summing alone would miss this. -/
theorem wrong_graph : check (table [0,2,2,2,0,3,1,3,0]) = false := by decide +kernel

theorem wrong_leaf : check (table refs 2) = false := by decide +kernel

theorem missing : check (table [0,1,2,2,0,3,1,3]) = false := by decide +kernel

theorem extra : check (table (refs ++ [0])) = false := by decide +kernel

theorem out_of_bounds : check (table [9,1,2,2,0,3,1,3,0]) = false := by decide +kernel

end Sample
end T21.Replay
