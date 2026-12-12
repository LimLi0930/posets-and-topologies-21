import Pivot

/-!
# Finite labelings and grouping by size

The grouping lemma counts each occurrence in a list. The list of objects
may have repetitions. The list of possible sizes has no repetitions.
-/

namespace T21.Grouping

open T21.Pivot

theorem length_bound {V : Type} (ys xs : List V) (nd : ys.Nodup)
    (sub : ∀ v, v ∈ ys → v ∈ xs) : ys.length ≤ xs.length := by
  classical
  induction ys generalizing xs with
  | nil => simp
  | cons a ys ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have ha := sub a (by simp)
    have pos := List.length_pos_of_mem ha
    have le := ih (xs.erase a) tail (by
      intro v hv
      have ne : v ≠ a := fun eq => fresh (eq ▸ hv)
      exact (List.mem_erase_of_ne ne).mpr (sub v (List.mem_cons_of_mem a hv)))
    rw [List.length_erase_of_mem ha] at le
    rw [List.length_cons]
    omega

/-- A covering list may repeat labels but cannot omit any enumerated label. -/
theorem enum_card_le {V : Type} (e : Enumeration V) (xs : List V)
    (h : ∀ v, v ∈ xs) : e.items.length ≤ xs.length :=
  length_bound e.items xs e.unique (fun v _ => h v)

/-- Label an enumerated type by the positions in its list, including the empty case. -/
noncomputable def enumFin {V : Type} (e : Enumeration V) :
    Bijection V (Fin e.items.length) where
  toFun v := Classical.choose (List.get_of_mem (e.all v))
  invFun := e.items.get
  left_inv v := Classical.choose_spec (List.get_of_mem (e.all v))
  right_inv i := by
    have inj : ∀ j k, e.items.get j = e.items.get k → j = k := by
      intro j k eq
      have diff := List.pairwise_iff_getElem.mp e.unique
      by_cases ne : j = k
      · exact ne
      apply False.elim
      rcases Fin.lt_or_lt_of_ne ne with lt | gt
      · exact diff _ _ j.isLt k.isLt lt eq
      · exact diff _ _ k.isLt j.isLt gt eq.symm
    exact inj _ _ (Classical.choose_spec (List.get_of_mem (e.all (e.items.get i))))

private def weight {A : Type} (xs : List A) (size : A → Nat) (f : Nat → Nat)
    (k : Nat) : Nat :=
  (xs.filter (fun a => decide (size a = k))).length * f k

private theorem add_one {A : Type} (xs : List A) (a : A) (size : A → Nat)
    (f : Nat → Nat) (ks : List Nat) (nd : ks.Nodup) (h : size a ∈ ks) :
    (ks.map (weight (a :: xs) size f)).sum =
      f (size a) + (ks.map (weight xs size f)).sum := by
  induction ks with
  | nil => cases h
  | cons k ks ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, List.sum_cons]
    by_cases eq : size a = k
    · subst k
      have rest : ks.map (weight (a :: xs) size f) = ks.map (weight xs size f) := by
        apply List.map_congr_left
        intro j hj
        have ne : size a ≠ j := fun e => fresh (e.symm ▸ hj)
        simp [weight, List.filter_cons, ne]
      rw [rest]
      simp only [weight, List.filter_cons, decide_eq_true_eq, if_true, List.length_cons,
        Nat.succ_mul]
      omega
    · have same : weight (a :: xs) size f k = weight xs size f k := by
        simp [weight, List.filter_cons, eq]
      rw [same, ih tail ((List.mem_cons.mp h).resolve_left eq)]
      omega

/-- Sum a function of the block count by collecting all objects of each size. -/
theorem group_sum {A : Type} (xs : List A) (size : A → Nat) (f : Nat → Nat)
    (n : Nat) (h : ∀ a, size a ≤ n) :
    (xs.map (fun a => f (size a))).sum =
      ((List.range (n+1)).map (fun k =>
        (xs.filter (fun a => decide (size a = k))).length * f k)).sum := by
  change _ = ((List.range (n+1)).map (weight xs size f)).sum
  induction xs with
  | nil =>
    have zero : ∀ ks : List Nat, (ks.map (weight ([] : List A) size f)).sum = 0 := by
      intro ks
      induction ks with
      | nil => rfl
      | cons k ks ih => rw [List.map_cons, List.sum_cons, ih]; simp [weight]
    exact (zero _).symm
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons, ih, add_one xs a size f _ List.nodup_range
      (List.mem_range.mpr (Nat.lt_succ_of_le (h a)))]

end T21.Grouping
