import Transform

/-!
# The diagonal of the Stirling transform

If two distinct labels have the same image in a quotient, erasing one
of them leaves a shorter list which still covers every block.
-/

namespace T21.Transform

open T21.Pivot T21.Grouping

/-- The partition with one singleton block for each label. -/
def singletons (n : Nat) : Setoid (Fin n) where
  r := Eq
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

theorem size_singletons (n : Nat) : size (singletons n) = n := by
  let e : Enumeration (Quotient (singletons n)) := {
    items := List.ofFn (Quotient.mk (singletons n))
    unique := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj lt
      rw [List.getElem_ofFn hi, List.getElem_ofFn hj]
      intro eq
      have same : i = j := congrArg Fin.val (Quotient.exact eq)
      exact (Nat.ne_of_lt lt) same
    all := Quotient.ind fun i => List.mem_ofFn.mpr ⟨i, rfl⟩ }
  exact (Enumeration.same_size (classes _) e).trans List.length_ofFn

/-- With as many blocks as labels, no two distinct labels can be equivalent. -/
theorem size_eq_iff {n : Nat} (s : Setoid (Fin n)) :
    size s = n ↔ s = singletons n := by
  constructor
  · intro h
    have inj (x y : Fin n) (rel : s.r x y) : x = y := by
      by_cases eq : x = y
      · exact eq
      let xs := List.ofFn (fun i : Fin n => i)
      have all (i : Fin n) : i ∈ xs := List.mem_ofFn.mpr ⟨i, rfl⟩
      have cover : ∀ q, q ∈ (xs.erase x).map (Quotient.mk s) := by
        apply Quotient.ind
        intro i
        by_cases same : i = x
        · subst i
          exact List.mem_map.mpr ⟨y, (List.mem_erase_of_ne (Ne.symm eq)).mpr (all y),
            (Quotient.sound rel).symm⟩
        · exact List.mem_map.mpr ⟨i, (List.mem_erase_of_ne same).mpr (all i), rfl⟩
      have le := enum_card_le (classes s) _ cover
      rw [List.length_map, List.length_erase_of_mem (all x), show xs.length = n from
        List.length_ofFn] at le
      unfold size at h
      have pos := x.isLt
      omega
    have same : s.r = (singletons n).r := by
      funext x y
      exact propext ⟨inj x y, fun eq => (show x = y from eq) ▸ s.iseqv.refl x⟩
    cases s
    cases same
    rfl
  · intro h
    rw [h, size_singletons]

private theorem unique_length {A : Type} {a : A} {xs : List A}
    (nd : xs.Nodup) (ha : a ∈ xs) (only : ∀ b ∈ xs, b = a) : xs.length = 1 := by
  cases xs with
  | nil => cases ha
  | cons b tail =>
    cases tail with
    | nil => rfl
    | cons c tail =>
      have eq := (only b (by simp)).trans (only c (by simp)).symm
      exact False.elim ((List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl eq)))

/-- Exactly one partition has n blocks on n labels, also when n = 0. -/
theorem stirling_self (n : Nat) : stirling n n = 1 := by
  unfold stirling
  apply unique_length (a := singletons n)
  · exact List.filter_sublist.nodup (partitions n).unique
  · exact List.mem_filter.mpr ⟨(partitions n).all _, decide_eq_true (size_singletons n)⟩
  · intro s hs
    exact (size_eq_iff s).mp (of_decide_eq_true (List.mem_filter.mp hs).2)

end T21.Transform
