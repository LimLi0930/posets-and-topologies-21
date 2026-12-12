import Diagonal

namespace T21.Transform

open T21.Pivot T21.Grouping

local instance {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    Decidable (∃ i, p i) :=
  decidable_of_iff (¬ ∀ i, ¬p i) (by simp)

/-- Isolate i and put the other two labels together. -/
private def isolate (i : Fin 3) : Setoid (Fin 3) where
  r x y := (x = i ↔ y = i)
  iseqv := ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩

private theorem two (i : Fin 3) : size (isolate i) = 2 := by
  obtain ⟨j, hj⟩ := (show ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i by decide) i
  let q := Quotient.mk (isolate i)
  have ne : q i ≠ q j := fun e => hj ((Quotient.exact e).mp rfl)
  let e : Enumeration (Quotient (isolate i)) := {
    items := [q i, q j]
    unique := by simp [ne]
    all := by
      apply Quotient.ind
      intro x
      by_cases h : x = i
      · subst x; exact List.mem_cons_self
      · have eq : q x = q j := Quotient.sound (show x = i ↔ j = i by simp [h, hj])
        exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr eq)) }
  exact Enumeration.same_size (classes _) e

private theorem classify (s : Setoid (Fin 3)) (h : size s = 2) :
    ∃ i, s = isolate i := by
  have b : Nonempty (Bijection (Quotient s) (Fin 2)) := by
    rw [← h]
    exact ⟨enumFin (classes s)⟩
  obtain ⟨b⟩ := b
  let f := fun x => b.toFun (Quotient.mk s x)
  have hit (j : Fin 2) : ∃ x, f x = j := by
    obtain ⟨x, hx⟩ := Quotient.exists_rep (b.invFun j)
    exact ⟨x, (congrArg b.toFun hx).trans (b.right_inv j)⟩
  -- Of the eight binary triples, the six nonconstant ones isolate one index.
  let tab := fun (a b c : Fin 2) (x : Fin 3) => if x = 0 then a else if x = 1 then b else c
  have table : ∀ a b c : Fin 2, (∀ j, ∃ x, tab a b c x = j) →
      ∃ i, ∀ x y, (tab a b c x = tab a b c y ↔ (x = i ↔ y = i)) := by decide
  have e : tab (f 0) (f 1) (f 2) = f := by
    funext x
    have cases : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> rfl
  have t := table (f 0) (f 1) (f 2)
  rw [e] at t
  obtain ⟨i, hi⟩ := t hit
  refine ⟨i, ?_⟩
  have same : s.r = (isolate i).r := by
    funext x y
    apply propext
    refine Iff.trans ?_ (hi x y)
    constructor
    · exact fun r => congrArg b.toFun (Quotient.sound r)
    · intro r
      exact Quotient.exact ((b.left_inv _).symm.trans ((congrArg b.invFun r).trans (b.left_inv _)))
  cases s
  cases same
  rfl

theorem stirling_three_two : stirling 3 2 = 3 := by
  let xs := (partitions 3).items.filter (fun s => decide (size s = 2))
  let ys := [isolate 0, isolate 1, isolate 2]
  have diff : ∀ i j : Fin 3, i ≠ j → isolate i ≠ isolate j := by
    intro i j ne eq
    obtain ⟨k, ki, kj⟩ :=
      (show ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j by decide) i j
    have r : (isolate j).r i k := by simp [isolate, ne, kj]
    rw [← eq] at r
    exact ki (r.mp rfl)
  have ny : ys.Nodup := by
    simp [ys, diff 0 1 (by decide), diff 0 2 (by decide), diff 1 2 (by decide)]
  have nx : xs.Nodup := List.filter_sublist.nodup (partitions 3).unique
  change xs.length = ys.length
  apply Nat.le_antisymm
  · apply length_bound _ _ nx
    intro s hs
    obtain ⟨i, rfl⟩ := classify s (of_decide_eq_true (List.mem_filter.mp hs).2)
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> simp [ys]
  · apply length_bound _ _ ny
    intro s hs
    apply List.mem_filter.mpr
    refine ⟨(partitions 3).all _, decide_eq_true ?_⟩
    simp [ys] at hs
    rcases hs with rfl | rfl | rfl <;> exact two _

end T21.Transform
