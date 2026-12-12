import Marked
import GroupSizes

/-!
# Multiplicity of a prescribed list of class sizes

Choose the labels of color zero, then color the remaining labels with the
remaining palette. This works for any finite palette, including empty
classes. The final specialization uses the seven colors of the wheel.
-/

namespace T21.Multinomial

open T21.Pivot T21.Subsets T21.FirstLayers
open T21.Arithmetic (factorial)

variable {n d k : Nat}

def total : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k+1, m => m 0 + total (k := k) (fun i => m i.succ)

def denominator : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 1
  | k+1, m => factorial (m 0) * denominator (k := k) (fun i => m i.succ)

def agrees (m : Fin k → Nat) (f : Fin n → Fin k) :=
  ∀ i, size (fun x => f x = i) = m i

abbrev Exact (n : Nat) {k : Nat} (m : Fin k → Nat) :=
  {f : Fin n → Fin k // agrees m f}

noncomputable def colorings (n : Nat) (m : Fin k → Nat) : Enumeration (Exact n m) :=
  restrict (Marked.vectors (labels k) n) (agrees m)

abbrev FixedZero (m : Fin (k+1) → Nat) (s : Subset n (m 0)) :=
  {f : Fin n → Fin (k+1) //
    (fun x => f x = 0) = s.val ∧
    ∀ i : Fin k, size (fun x => f x = i.succ) = m i.succ}

def bySet (n : Nat) (m : Fin (k+1) → Nat) :
    Bijection (Exact n m) ((s : Subset n (m 0)) × FixedZero m s) where
  toFun f := ⟨⟨fun x => f.val x = 0, f.property 0⟩, ⟨f.val,rfl,fun i => f.property i.succ⟩⟩
  invFun a := ⟨a.snd.val, by
    intro i
    induction i using Fin.cases with
    | zero => rw [a.snd.property.1, a.fst.property]
    | succ j => exact a.snd.property.2 j⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨s,hs⟩, ⟨f,e,h⟩⟩
    change (fun x => f x = 0) = s at e
    subst s
    rfl

section Complement

variable {p : Fin n → Prop} (b : Bijection (Fin d) {x // ¬ p x})

private noncomputable def build (g : Fin d → Fin k) (x : Fin n) : Fin (k+1) := by
  classical
  exact if h : p x then 0 else (g (b.invFun ⟨x,h⟩)).succ

private theorem build_zero (g : Fin d → Fin k) (x : Fin n) :
    build b g x = 0 ↔ p x := by
  by_cases h : p x <;> simp [build,h, Fin.succ_ne_zero]

private theorem build_succ (g : Fin d → Fin k) (i : Fin d) :
    build b g (b.toFun i).val = (g i).succ := by
  simp [build, (b.toFun i).property, b.left_inv]

private noncomputable def remove (f : Fin n → Fin (k+1))
    (h : (fun x => f x = 0) = p) (i : Fin d) : Fin k :=
  (f (b.toFun i).val).pred (fun eq =>
    (b.toFun i).property ((congrFun h _).mp eq))

private theorem remove_succ (f : Fin n → Fin (k+1)) (h : (fun x => f x = 0) = p)
    (i : Fin d) : f (b.toFun i).val = (remove b f h i).succ :=
  (Fin.succ_pred _ _).symm

/-- Each nonzero class is preserved bijectively when renumbering the complement. -/
private theorem same_size (f : Fin n → Fin (k+1)) (g : Fin d → Fin k)
    (zero : (fun x => f x = 0) = p)
    (succ : ∀ i, f (b.toFun i).val = (g i).succ) (j : Fin k) :
    size (fun x => g x = j) = size (fun x => f x = j.succ) := by
  have out (x : {x // f x = j.succ}) : ¬p x.val :=
    fun h => j.succ_ne_zero (x.property.symm.trans ((congrFun zero _).mpr h))
  let iso : Bijection {i // g i = j} {x // f x = j.succ} := {
    toFun i := ⟨(b.toFun i.val).val, (succ _).trans (congrArg Fin.succ i.property)⟩
    invFun x := ⟨b.invFun ⟨x.val,out x⟩, by
      apply Fin.succ_inj.mp
      rw [← succ, b.right_inv]
      exact x.property⟩
    left_inv i := Subtype.ext (b.left_inv _)
    right_inv x := by
      apply Subtype.ext
      change (b.toFun (b.invFun ⟨x.val,out x⟩)).val = x.val
      rw [b.right_inv] }
  let e := restrict (labels d) (fun x => g x = j)
  let t := restrict (labels n) (fun x => f x = j.succ)
  have h := Enumeration.same_size e (Enumeration.transport iso t)
  rw [Enumeration.transport, List.length_map] at h
  exact (restrict_length _ _).symm.trans (h.trans (restrict_length _ _))

end Complement

noncomputable def complement (m : Fin (k+1) → Nat) (s : Subset n (m 0))
    (h : d + m 0 = n) :
    Bijection (FixedZero m s) (Exact d (fun i : Fin k => m i.succ)) :=
  let b := outside s h
  { toFun f := ⟨remove b f.val f.property.1, fun i =>
      (same_size b _ _ f.property.1 (remove_succ b _ _) i).trans (f.property.2 i)⟩
    invFun g := ⟨build b g.val, funext (fun x => propext (build_zero b g.val x)), fun i =>
      (same_size b _ _ (funext (fun x => propext (build_zero b g.val x)))
        (build_succ b g.val) i).symm.trans (g.property i)⟩
    left_inv f := by
      apply Subtype.ext
      funext x
      change build b (remove b f.val f.property.1) x = f.val x
      by_cases hx : s.val x
      · exact ((build_zero b _ x).mpr hx).trans ((congrFun f.property.1 x).mpr hx).symm
      · have eq := (build_succ b (remove b f.val f.property.1) (b.invFun ⟨x,hx⟩)).trans
          (remove_succ b _ _ _).symm
        rw [b.right_inv] at eq
        exact eq
    right_inv g := by
      apply Subtype.ext
      funext i
      apply Fin.succ_inj.mp
      exact (remove_succ b (build b g.val) (funext fun x =>
        propext (build_zero b g.val x)) i).symm.trans (build_succ b g.val i) }

theorem choose_first (n : Nat) (m : Fin (k+1) → Nat) (h : d + m 0 = n) :
    (colorings n m).items.length =
      choose n (m 0) * (colorings d (fun i : Fin k => m i.succ)).items.length := by
  rw [← subsets_length]
  exact uniform_sum (subsets n (m 0)) (fun s => complement m s h)
    (colorings d _) (bySet n m) (colorings n m)

theorem exact_product (n : Nat) (m : Fin k → Nat) (h : total m = n) :
    (colorings n m).items.length * denominator m = factorial n := by
  induction k generalizing n with
  | zero =>
    subst n
    let f : Exact 0 m := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    let e : Enumeration (Exact 0 m) := {
      items := [f]
      unique := by simp
      all g := List.mem_singleton.mpr (Subtype.ext (funext fun i => Fin.elim0 i)) }
    rw [Enumeration.same_size _ e]
    rfl
  | succ k ih =>
    let r := fun i : Fin k => m i.succ
    have e : m 0 + total r = n := h
    have d : total r = n - m 0 := by omega
    rw [choose_first n m (d := total r) (by omega), denominator, Nat.mul_assoc,
      Nat.mul_left_comm _ (factorial (m 0)), ih (total r) r rfl, d]
    exact Marked.choose_factor n (m 0) (by omega)

theorem denominator_pos (m : Fin k → Nat) : 0 < denominator m := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Marked.factorial_pos _) (ih _)

/-- The number of labeled colorings with prescribed sizes m₀, …, mₖ₋₁
is n! divided by the product of all mᵢ!, with no truncation. -/
theorem multiplicity (n : Nat) (m : Fin k → Nat) (h : total m = n) :
    (colorings n m).items.length = factorial n / denominator m := by
  rw [← exact_product n m h, Nat.mul_div_cancel _ (denominator_pos _)]

open T21.GroupSizes
open T21.Colors (Color)

theorem size_agrees (c : Fin n → Color) (i : Color) :
    size (fun x => c x = i) = sizes (labels n) c i := by
  unfold size Subsets.select sizes
  congr 1
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]

theorem wheel_multiplicity (cs : Enumeration (Fin n → Color)) (m : Color → Nat)
    (h : total m = n) :
    (Subsets.select cs.items (fun c => sizes (labels n) c = m)).length =
      factorial n / denominator m := by
  have pred : (fun c => sizes (labels n) c = m) = (fun c => agrees m c) := by
    funext c
    apply propext
    simp only [agrees, size_agrees, funext_iff]
  rw [pred, ← restrict_length, Enumeration.same_size _ (colorings n m), multiplicity n m h]

end T21.Multinomial
