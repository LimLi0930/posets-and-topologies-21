import Examples
import Arithmetic

/-!
# Stirling coefficients from actual partitions

The new label is zero, and the old labels are the successors. It either
forms a singleton or joins exactly one existing quotient class. This
decomposition of partitions gives the recurrence at every size. Finite
arithmetic checks then identify the coefficients in the numerical transform.
-/

namespace T21.Transform

open T21.Pivot T21.Grouping

namespace Insertion

variable {n : Nat}

private def withNone {A : Type} (e : Enumeration A) : Enumeration (Option A) where
  items := none :: e.items.map some
  unique := by
    apply List.nodup_cons.mpr
    refine ⟨by simp, List.pairwise_map.mpr ?_⟩
    exact List.Pairwise.imp (fun {_ _} ne eq => ne (Option.some.inj eq)) e.unique
  all := by
    intro a
    cases a with
    | none => exact List.mem_cons_self
    | some x => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, e.all x, rfl⟩)

/-- The labels are in the same block precisely when they share a color. -/
private def kernel {A : Type} (f : Fin n → A) : Setoid (Fin n) where
  r x y := f x = f y
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

private theorem size_kernel {A : Type} (f : Fin n → A) (e : Enumeration A)
    (onto : ∀ a, ∃ i, f i = a) : size (kernel f) = e.items.length := by
  let q := Quotient.mk (kernel f)
  let b : Bijection A (Quotient (kernel f)) := {
    toFun a := q (Classical.choose (onto a))
    invFun := Quotient.lift f (fun _ _ h => h)
    left_inv a := Classical.choose_spec (onto a)
    right_inv := Quotient.ind fun i =>
      Quotient.sound (s := kernel f) (Classical.choose_spec (onto (f i))) }
  have h := Enumeration.same_size (Enumeration.transport b (classes (kernel f))) e
  exact (List.length_map b.invFun).symm.trans h

/-- Choose no old class for a singleton, or an existing class for a join. -/
def extend (s : Setoid (Fin n)) : Option (Quotient s) → Setoid (Fin (n+1))
  | none => kernel (Fin.cases (motive := fun _ => Option (Quotient s))
      none (fun i => some (Quotient.mk s i)))
  | some q => kernel (Fin.cases (motive := fun _ => Quotient s) q (Quotient.mk s))

theorem new_size (s : Setoid (Fin n)) : size (extend s none) = size s + 1 := by
  rw [extend, size_kernel _ (withNone (classes s))]
  · simp [withNone, size]
  · intro a
    cases a with
    | none => exact ⟨0, rfl⟩
    | some q =>
      obtain ⟨i, rfl⟩ := Quotient.exists_rep q
      exact ⟨i.succ, rfl⟩

theorem join_size (s : Setoid (Fin n)) (q : Quotient s) :
    size (extend s (some q)) = size s := by
  rw [extend, size_kernel _ (classes s)]
  · rfl
  · intro a
    obtain ⟨i, rfl⟩ := Quotient.exists_rep a
    exact ⟨i.succ, rfl⟩

theorem old (s : Setoid (Fin n)) (q : Option (Quotient s)) (i j : Fin n) :
    (extend s q).r i.succ j.succ ↔ s.r i j := by
  cases q <;> simp only [extend, kernel, Fin.cases_succ, Option.some.injEq] <;>
    exact ⟨Quotient.exact, Quotient.sound⟩

theorem zero (s : Setoid (Fin n)) (q : Option (Quotient s)) (i : Fin n) :
    (extend s q).r 0 i.succ ↔ q = some (Quotient.mk s i) := by
  cases q <;> simp [extend, kernel]

private theorem same {A : Type} {s t : Setoid A}
    (h : ∀ x y, s.r x y ↔ t.r x y) : s = t := by
  have e : s.r = t.r := funext fun x => funext fun y => propext (h x y)
  cases s; cases t; cases e; rfl

abbrev Choice (n : Nat) := Σ s : Setoid (Fin n), Option (Quotient s)

def insert (c : Choice n) := extend c.1 c.2

theorem insert_injective (a b : Choice n) (e : insert a = insert b) : a = b := by
  obtain ⟨s,q⟩ := a
  obtain ⟨t,r⟩ := b
  change extend s q = extend t r at e
  have eq : s = t := by
    apply same
    intro i j
    rw [← old s q i j, ← old t r i j, e]
  subst t
  have mem (i : Fin n) : (q = some (Quotient.mk s i)) ↔ r = some (Quotient.mk s i) := by
    rw [← zero, ← zero, e]
  have qr : q = r := by
    cases q with
    | some q =>
      obtain ⟨i, rfl⟩ := Quotient.exists_rep q
      exact ((mem i).mp rfl).symm
    | none =>
      cases r with
      | none => rfl
      | some r =>
        obtain ⟨i, rfl⟩ := Quotient.exists_rep r
        exact (mem i).mpr rfl
  rw [qr]

theorem insert_surjective (t : Setoid (Fin (n+1))) : ∃ a : Choice n, insert a = t := by
  let s : Setoid (Fin n) := {
    r i j := t.r i.succ j.succ
    iseqv := ⟨fun _ => t.iseqv.refl _, t.iseqv.symm, t.iseqv.trans⟩ }
  have choice : ∃ q : Option (Quotient s), ∀ i : Fin n,
      q = some (Quotient.mk s i) ↔ t.r 0 i.succ := by
    by_cases h : ∃ j : Fin n, t.r 0 j.succ
    · obtain ⟨j,hj⟩ := h
      refine ⟨some (Quotient.mk s j), fun i => ?_⟩
      rw [Option.some.injEq]
      exact ⟨fun e => t.iseqv.trans hj (Quotient.exact (s := s) e),
        fun hi => Quotient.sound (s := s) (t.iseqv.trans (t.iseqv.symm hj) hi)⟩
    · exact ⟨none, fun i => ⟨(fun e => nomatch e), fun hi => False.elim (h ⟨i,hi⟩)⟩⟩
  obtain ⟨q,hq⟩ := choice
  refine ⟨⟨s,q⟩, ?_⟩
  change extend s q = t
  apply same
  intro x y
  have z (i : Fin n) := (zero s q i).trans (hq i)
  induction x using Fin.cases with
  | zero =>
    induction y using Fin.cases with
    | zero => exact ⟨fun _ => t.iseqv.refl _, fun _ => (extend s q).iseqv.refl _⟩
    | succ j => exact z j
  | succ i =>
    induction y using Fin.cases with
    | zero =>
      exact ⟨fun h => t.iseqv.symm ((z i).mp ((extend s q).iseqv.symm h)),
        fun h => (extend s q).iseqv.symm ((z i).mpr (t.iseqv.symm h))⟩
    | succ j => exact old s q i j

private noncomputable def choices (n : Nat) : Enumeration (Choice n) :=
  Enumeration.sigma (partitions n) (fun s => withNone (classes s))

/-- Enumerate the new partitions without trusting an order on their blocks. -/
noncomputable def generated (n : Nat) : Enumeration (Setoid (Fin (n+1))) where
  items := (choices n).items.map insert
  unique := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {_ _} ne e => ne (insert_injective _ _ e)) (choices n).unique
  all t := by
    obtain ⟨c,hc⟩ := insert_surjective t
    exact List.mem_map.mpr ⟨c, (choices n).all c, hc⟩

private noncomputable def row (s : Setoid (Fin n)) : List (Setoid (Fin (n+1))) :=
  extend s none :: (classes s).items.map (fun q => extend s (some q))

private theorem generated_rows (n : Nat) :
    (generated n).items = (partitions n).items.flatMap row := by
  change (((partitions n).items.flatMap (fun s =>
    (withNone (classes s)).items.map (fun q => (⟨s,q⟩ : Choice n)))).map insert) = _
  rw [List.map_flatMap]
  simp only [withNone, List.map_cons, List.map_map]
  rfl

private noncomputable def hasSize (k : Nat) (s : Setoid (Fin n)) := decide (size s = k)

private theorem join_count (s : Setoid (Fin n)) (k : Nat) (qs : List (Quotient s)) :
    ((qs.map (fun q => extend s (some q))).filter (hasSize k)).length =
      if size s = k then qs.length else 0 := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons, List.filter_cons]
    by_cases e : size s = k <;> simp [hasSize, join_size, e] at ih ⊢ <;> exact ih

private theorem row_count (s : Setoid (Fin n)) (k : Nat) :
    ((row s).filter (hasSize (k+1))).length =
      (if size s = k then 1 else 0) + (if size s = k+1 then k+1 else 0) := by
  rw [row, List.filter_cons]
  have eq : hasSize (k+1) (extend s none) = true ↔ size s = k := by
    simp [hasSize, new_size]
  simp only [eq]
  by_cases h : size s = k
  · rw [if_pos h, List.length_cons, join_count]
    simp [h]
  · rw [if_neg h, join_count]
    by_cases j : size s = k+1
    · simp [h, j, show (classes s).items.length = k+1 from j]
    · simp [h, j]

private theorem rows_count (xs : List (Setoid (Fin n))) (k : Nat) :
    ((xs.flatMap row).filter (hasSize (k+1))).length =
      (xs.filter (hasSize k)).length + (k+1) * (xs.filter (hasSize (k+1))).length := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, row_count, ih,
      List.filter_cons, List.filter_cons]
    have h (j : Nat) : hasSize j s = true ↔ size s = j := by simp [hasSize]
    simp only [h]
    split <;> split <;> (try simp only [List.length_cons, Nat.mul_succ]) <;> omega

private theorem filter_length {A : Type} (e f : Enumeration A) (p : A → Bool) :
    (e.items.filter p).length = (f.items.filter p).length := by
  apply Nat.le_antisymm
  · apply length_bound _ _ (List.filter_sublist.nodup e.unique)
    exact fun a h => List.mem_filter.mpr ⟨f.all a, (List.mem_filter.mp h).2⟩
  · apply length_bound _ _ (List.filter_sublist.nodup f.unique)
    exact fun a h => List.mem_filter.mpr ⟨e.all a, (List.mem_filter.mp h).2⟩

end Insertion

open Insertion

/-- Adding a label creates a new block or chooses one of the k+1 old blocks. -/
theorem stirling_succ (n k : Nat) :
    stirling (n+1) (k+1) = stirling n k + (k+1) * stirling n (k+1) := by
  change ((partitions (n+1)).items.filter (hasSize (k+1))).length = _
  rw [filter_length _ (generated n), generated_rows, rows_count]
  rfl

theorem stirling_above {n k : Nat} (h : n < k) : stirling n k = 0 := by
  unfold stirling
  rw [List.filter_eq_nil_iff.mpr, List.length_nil]
  intro s _
  simp [Nat.ne_of_lt (Nat.lt_of_le_of_lt (size_le s) h)]

/-!
The arithmetic module computes a different expression, using inclusion and
exclusion. Check its initial row, first column and recurrence on the finite
square required by the paper. All three checks use kernel reduction.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem initial : Arithmetic.stirling 0 0 = 1 ∧
    ∀ k : Fin 21, Arithmetic.stirling 0 (k.val+1) = 0 := by decide

private theorem firstColumn : ∀ n : Fin 21, Arithmetic.stirling (n.val+1) 0 = 0 := by
  decide

private theorem recurrence : ∀ n k : Fin 21,
    Arithmetic.stirling (n.val+1) (k.val+1) =
      Arithmetic.stirling n.val k.val + (k.val+1) * Arithmetic.stirling n.val (k.val+1) := by
  decide

/-- All coefficients used for topologies on at most 21 labels agree with
the cardinalities of partitions, independently of all poset counts. -/
theorem stirling_checked (n k : Nat) (hn : n ≤ 21) (hk : k ≤ 21) :
    stirling n k = Arithmetic.stirling n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact (stirling_self 0).trans initial.1.symm
    | succ k => exact (stirling_above (Nat.succ_pos k)).trans (initial.2 ⟨k, by omega⟩).symm
  | succ n ih =>
    cases k with
    | zero => exact (Examples.zero_blocks n).trans (firstColumn ⟨n, by omega⟩).symm
    | succ k =>
      rw [stirling_succ, ih k (by omega) (by omega), ih (k+1) (by omega) hk]
      exact (recurrence ⟨n, by omega⟩ ⟨k, by omega⟩).symm

theorem stirling21 (k : Nat) (hk : k ≤ 21) :
    stirling 21 k = Arithmetic.stirling 21 k :=
  stirling_checked 21 k (Nat.le_refl _) hk

end T21.Transform
