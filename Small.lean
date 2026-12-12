import General

/-!
# Small certificates for vertex deletion

Use an explicit list of branches, proving completeness and absence of
duplicates. Each resulting graph is checked independently.
-/

namespace T21.General
open T21.Pivot

theorem posets_one : posets 1 = 1 := by
  have h : offDiagonal (Fin 1) = fun _ _ => False := by
    funext i j
    apply propext
    exact ⟨fun e => e (Subsingleton.elim i j), False.elim⟩
  rw [posets_count, h, base_count]

private abbrev Root (n : Nat) := offDiagonal (Option (Fin n))

private theorem split_count (n : Nat) (e : Enumeration (Branch (Root n))) :
    posets (n+1) = (e.items.map (fun q => count (remaining (Root n) q))).sum := by
  let f := pivotZero n
  let g : Bijection (Option (Fin n)) (Fin (n+1)) :=
    ⟨f.invFun, f.toFun, f.right_inv, f.left_inv⟩
  let labels := List.ofFn (fun i : Fin n => i)
  have cover : ∀ i, i ∈ labels := fun i => List.mem_ofFn.mpr ⟨i, rfl⟩
  have h := deletion_count (unrestricted _) labels cover
  rw [unrestricted_optional] at h
  rw [posets_count_on g]
  exact h e

/-- Each other label is unrelated, below or above the pivot. -/
private def branch {n} (c : Fin n → Fin 3) : Branch (Root n) where
  D i := c i = 1
  U i := c i = 2
  incoming _ _ := by simp [Root, offDiagonal]
  outgoing _ _ := by simp [Root, offDiagonal]
  separate i d u := (by decide : (1 : Fin 3) ≠ 2) (d.symm.trans u)

private def single (c : Fin 3) : Branch (Root 1) := branch (fun _ => c)

private def twoBranches : Enumeration (Branch (Root 1)) where
  items := [single 0, single 1, single 2]
  unique := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
    have h01 : single 0 ≠ single 1 := fun h =>
      (by decide : (0 : Fin 3) ≠ 1) ((congrArg (fun q => q.D 0) h).mpr rfl)
    have h02 : single 0 ≠ single 2 := fun h =>
      (by decide : (0 : Fin 3) ≠ 2) ((congrArg (fun q => q.U 0) h).mpr rfl)
    have h12 : single 1 ≠ single 2 := fun h =>
      (by decide : (1 : Fin 3) ≠ 2) ((congrArg (fun q => q.U 0) h).mpr rfl)
    simp [h01, h02, h12]
  all := by
    intro q
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    by_cases d : q.D 0
    · have u : ¬q.U 0 := q.separate 0 d
      right
      left
      apply Branch.ext <;> intro i <;> rw [Subsingleton.elim i 0] <;> simp [single, branch, d, u]
    by_cases u : q.U 0
    · right
      right
      apply Branch.ext <;> intro i <;> rw [Subsingleton.elim i 0] <;> simp [single, branch, d, u]
    left
    apply Branch.ext <;> intro i <;> rw [Subsingleton.elim i 0] <;> simp [single, branch, d, u]

theorem posets_two : posets 2 = 3 := by
  have h (q : Branch (Root 1)) : remaining (Root 1) q = fun _ _ => False := by
    funext i j
    apply propext
    exact ⟨fun e => e.1 (congrArg some (Subsingleton.elim i j)), False.elim⟩
  rw [split_count 1 twoBranches]
  simp [twoBranches, h, base_count]

private noncomputable def color (q : Branch (Root 2)) (i : Fin 2) : Fin 3 := by
  classical
  exact if q.D i then 1 else if q.U i then 2 else 0

private def pair (p : Fin 3 × Fin 3) : Branch (Root 2) :=
  branch (fun i => if i = 0 then p.1 else p.2)

private noncomputable def pairCode : Bijection (Branch (Root 2)) (Fin 3 × Fin 3) where
  toFun q := (color q 0, color q 1)
  invFun := pair
  left_inv q := by
    classical
    have d (i) : color q i = 1 ↔ q.D i := by
      unfold color
      by_cases h : q.U i <;> simp [h]
    have u (i) : color q i = 2 ↔ q.U i := by
      by_cases h : q.D i
      · have nh : ¬q.U i := q.separate i h
        simp [color, h, nh]
      · simp [color, h]
    apply Branch.ext <;> intro i <;>
      rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl <;>
      simp [pair, branch, d, u]
  right_inv p := by
    classical
    have c (i : Fin 2) : color (pair p) i = (if i = 0 then p.1 else p.2) := by
      simp only [color, pair, branch]
      split <;> split <;> first | omega | (split <;> omega)
    simp [c]

private def pairs : Enumeration (Fin 3 × Fin 3) where
  items := [(0,0),(1,1),(2,2),(1,2),(2,1),(0,1),(1,0),(0,2),(2,0)]
  unique := by decide
  all := by
    rintro ⟨x,y⟩
    revert x y
    decide

private def arrow (a b : Fin 2) : Rel (Fin 2) := fun i j => i = a ∧ j = b

private theorem one_arrow (a b : Fin 2) (ne : a ≠ b) : count (arrow a b) = 2 := by
  let z : Selection (arrow a b) := ⟨fun _ _ => False, by
    exact ⟨fun _ _ h => False.elim h, fun _ _ h _ => h, fun _ _ _ h _ _ => h⟩⟩
  let t : Selection (arrow a b) := ⟨arrow a b, by
    exact ⟨fun _ _ => id, fun _ _ h k => ne (h.1.symm.trans k.2), fun _ _ _ _ _ => id⟩⟩
  have h : z ≠ t := fun e => (congrArg (fun s => s.val a b) e).mpr ⟨rfl,rfl⟩
  have all : ∀ s : Selection (arrow a b), s ∈ [z,t] := by
    intro s
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    by_cases e : s.val a b
    · right
      apply Subtype.ext
      funext i j
      apply propext
      refine ⟨s.property.sub i j, ?_⟩
      change arrow a b i j → _
      rintro ⟨rfl,rfl⟩
      exact e
    · left
      apply Subtype.ext
      funext i j
      apply propext
      refine ⟨fun x => ?_, False.elim⟩
      obtain ⟨rfl,rfl⟩ := s.property.sub i j x
      exact e x
  exact count_eq ⟨[z,t], by simp [h], all⟩

private def childGraph (p : Fin 3 × Fin 3) : Rel (Fin 2) :=
  if p.1 = p.2 then offDiagonal _
  else if p.1 = 0 then (if p.2 = 1 then arrow 1 0 else arrow 0 1)
  else if p.2 = 0 then (if p.1 = 1 then arrow 0 1 else arrow 1 0)
  else fun _ _ => False

private theorem child_check (p : Fin 3 × Fin 3) :
    remaining (Root 2) (pair p) = childGraph p := by
  obtain ⟨x,y⟩ := p
  funext i j
  apply propext
  revert x y i j
  have move (p : Prop) [Decidable p] (f g : Rel (Fin 2)) (i j : Fin 2) :
      (if p then f else g) i j = (if p then f i j else g i j) := by split <;> rfl
  simp only [remaining, Root, offDiagonal, pair, branch, childGraph, arrow, move]
  decide

theorem posets_three : posets 3 = 19 := by
  have k := (posets_count 2).symm.trans posets_two
  have a := one_arrow 0 1 (by decide)
  have b := one_arrow 1 0 (by decide)
  rw [split_count 2 (Enumeration.transport pairCode pairs)]
  simp [Enumeration.transport, pairs, pairCode, child_check, childGraph, k, a, b, base_count]

end T21.General
