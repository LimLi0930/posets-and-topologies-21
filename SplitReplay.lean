import SymReplay

/-!
# Checking deletion certificates in bounded batches

The suffix of the node list is checked once. A separate proof covers each
preceding group using that same suffix as the reference table. At the root,
which may have many more branches than a single child, the generated list
of child graphs is divided into consecutive batches. The proof joins them
without relying on any claimed branch count or intermediate total.
-/

namespace T21.SplitReplay
open T21.SymReplay T21.VerifiedCounts

/-- Check only the new rows, allowing references to an already checked tail. -/
def prependCheck (tail : List Node) : List Node → Bool
  | [] => true
  | x :: xs => prependCheck tail xs && checkNode (xs ++ tail) x

theorem prepend_ok (xs tail : List Node) (hx : prependCheck tail xs = true)
    (ht : check tail = true) : check (xs ++ tail) = true := by
  induction xs with
  | nil => exact ht
  | cons x xs ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp hx
    rw [List.cons_append, check, ih a, b]
    rfl

private theorem total_append {n : Nat} (tail : List Node)
    (gs hs : List (Graph n)) (rs ts : List Ref) (a b : Nat)
    (h : total tail gs rs = some a) (k : total tail hs ts = some b) :
    total tail (gs ++ hs) (rs ++ ts) = some (a + b) := by
  induction gs generalizing rs a with
  | nil =>
    cases rs with
    | nil =>
      have e : 0 = a := Option.some.inj h
      rw [← e, Nat.zero_add]
      exact k
    | cons => contradiction
  | cons g gs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      rw [total] at h
      cases hr : tail[r.key]? with
      | none => simp [hr] at h
      | some x =>
        cases ht : total tail gs rs with
        | none => simp [hr, ht] at h
        | some t =>
          by_cases he : matchesRef g x r = true
          · simp [hr, ht, he] at h
            rw [List.cons_append, List.cons_append, total, hr, ih rs t ht]
            simp [he, ← h, Nat.add_assoc]
          · simp [hr, ht, he] at h

/-- Join two disjoint consecutive parts, covering the entire branch list. -/
theorem join {n : Nat} (tail : List Node) (gs : List (Graph n)) (k : Nat)
    (rs ts : List Ref) (a b : Nat)
    (h : total tail (gs.take k) rs = some a)
    (t : total tail (gs.drop k) ts = some b) :
    total tail gs (rs ++ ts) = some (a + b) := by
  have e := total_append tail _ _ _ _ _ _ h t
  rwa [List.take_append_drop] at e

/-- The child graphs of the complete initial graph on n+1 labels. -/
def initial (n : Nat) : List (Graph n) :=
  let g : Graph (n+1) := fun _ _ => true
  (branches g).map (cut g)

theorem root_ok (n v : Nat) (rs : List Ref) (xs : List Node)
    (hx : check xs = true) (h : total xs (initial n) rs = some v) :
    check (root (n+1) v rs :: xs) = true := by
  rw [check, hx, Bool.true_and]
  exact beq_iff_eq.mpr h

end T21.SplitReplay
