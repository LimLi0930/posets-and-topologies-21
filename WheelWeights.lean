import WheelTriples

/-!
# Counting the choices of a third label

A wheel coloring of the remaining n labels has as many choices of a
third incomparable label as it has vertices of color zero. Alternatively
we can choose that label first and prescribe its color.
-/
namespace T21.WheelWeights

open T21.FirstLayers T21.Pivot T21.Colors T21.VerifiedCounts
open T21.Rotation T21.Subsets T21.GroupSizes T21.WheelTriples

variable {V : Type}

theorem coded_ext {a b : Coded V} (hc : a.fst = b.fst) (he : a.snd.val = b.snd.val) :
    a = b := by
  rcases a with ⟨c,⟨r,hr⟩⟩
  rcases b with ⟨d,⟨s,hs⟩⟩
  change c = d at hc
  change r = s at he
  subst d s
  rfl

def pull (f : Bijection V V) (a : Coded V) : Coded V :=
  ⟨a.fst ∘ f.toFun, (GroupSizes.rename (c := a.fst ∘ f.toFun) (d := a.fst)
    f (fun _ => rfl)).invFun a.snd⟩

theorem pull_twice (f g : Bijection V V) (inv : ∀ x, f.toFun (g.toFun x) = x)
    (a : Coded V) : pull g (pull f a) = a := by
  apply coded_ext
  · funext i
    exact congrArg a.fst (inv i)
  · funext i j
    change a.snd.val (f.toFun (g.toFun i)) (f.toFun (g.toFun j)) = _
    rw [inv, inv]

def move (f : Bijection V V) (i j : V) (h : f.toFun j = i) :
    Bijection (FixedAt i) (FixedAt j) where
  toFun a := ⟨pull f a.val, (congrArg a.val.fst h).trans a.property⟩
  invFun a := ⟨pull (rev f) a.val,
    (congrArg a.val.fst ((congrArg f.invFun h.symm).trans (f.left_inv _))).trans a.property⟩
  left_inv _ := Subtype.ext (pull_twice _ _ f.right_inv _)
  right_inv _ := Subtype.ext (pull_twice _ _ f.left_inv _)

noncomputable def movePoint (i j : V) : Bijection (FixedAt i) (FixedAt j) := by
  classical
  let s := fun x => if x = j then i else if x = i then j else x
  have h : ∀ x, s (s x) = x := by
    intro x
    by_cases ij : i = j
    · subst i; by_cases e : x = j <;> simp [s,e]
    by_cases h : x = i
    · subst x; simp [s,ij]
    by_cases g : x = j
    · subst x; simp [s,ij]
    simp [s,h,g]
  exact move ⟨s,s,h,h⟩ i j (show s j = i by simp [s])

abbrev WithCenter (c : V → Color) :=
  (_ : {i // c i = 0}) × Selection (wheel c)

def byPoint (V : Type) :
    Bijection ((c : V → Color) × WithCenter c) ((i : V) × FixedAt i) where
  toFun a := ⟨a.snd.fst.val, ⟨⟨a.fst,a.snd.snd⟩,a.snd.fst.property⟩⟩
  invFun a := ⟨a.snd.val.fst, ⟨⟨a.fst,a.snd.property⟩,a.snd.val.snd⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def fiber (e : Enumeration V) (c : V → Color) :
    Enumeration (WithCenter c) :=
  Enumeration.sigma (Subsets.restrict e (fun i => c i = 0)) (fun _ => selections e c)

theorem fiber_size (e : Enumeration V) (c : V → Color) :
    (fiber e c).items.length = sizes e c 0 * count (wheel c) := by
  let labels := Subsets.restrict e (fun i => c i = 0)
  have n : labels.items.length = sizes e c 0 := by
    rw [Subsets.restrict_length]
    unfold sizes Subsets.select
    congr 1
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
  rw [← n, count_eq (selections e c)]
  exact uniform_sum labels (fun _ => identityIso _) (selections e c) (identityIso _) _

theorem center_count (e : Enumeration V) (cs : Enumeration (V → Color))
    (j : V) (ys : Enumeration (FixedAt j)) :
    (cs.items.map (fun c => sizes e c 0 * count (wheel c))).sum =
      e.items.length * ys.items.length := by
  have h := uniform_sum e (fun i => movePoint i j) ys (byPoint V)
    (Enumeration.sigma cs (fiber e))
  rw [Enumeration.sigma_size] at h
  simp only [fiber_size] at h
  exact h

noncomputable def weighted (n : Nat) : Nat :=
  ((Wheels.colorings n).items.map (fun c => sizes (points n) c 0 * count (wheel c))).sum

theorem fixed (m : Nat) :
    weighted (m+1) = (m+1) * (Antichains.prescribed m 3).items.length := by
  let ys := Enumeration.transport (rev (identify m)) (Antichains.prescribed m 3)
  have h := center_count (points (m+1)) (Wheels.colorings (m+1))
    (none : Option (Labels m)) ys
  rw [points_size] at h
  unfold ys at h
  simp only [Enumeration.transport, List.length_map] at h
  exact h

/-- A₃ has six orderings of its three labels. The ordered pair contributing
the first two labels can be chosen in (m+3)(m+2) ways. -/
theorem six (m : Nat) :
    6 * Antichains.total (m+3) 3 = (m+3)*(m+2)*weighted (m+1) := by
  rw [Antichains.total_formula, fixed, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have e : 6 * choose (m+3) 3 = (m+3)*(m+2)*(m+1) := by
    rw [show 6 = 2 * 3 by rfl, Nat.mul_assoc, Antichains.choose_step (m+2) 2,
      Nat.mul_left_comm, Antichains.choose_step (m+1) 1, choose_one, Nat.mul_assoc]
  rw [e]

def run (n : Nat) : Nat :=
  ((Wheels.colorings n).items.map
    (fun c => sizes (points n) c 0 * solve n (Wheels.graphOf c))).sum

theorem correct (n : Nat) : weighted n = run n := by
  simp only [weighted, run, Wheels.value]

theorem executable (m n d e : Nat) (h : n = m+3) (hd : d = m+2) (he : e = m+1) :
    6 * Antichains.total n 3 = n * d * run e := by
  rw [h, hd, he, ← correct, six]

theorem twenty : 6 * Antichains.total 20 3 = 20 * 19 * run 18 :=
  executable 17 20 19 18 rfl rfl rfl

set_option maxRecDepth 6000 in
theorem small : run 2 = 30 := by decide +kernel

end T21.WheelWeights
