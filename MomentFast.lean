import MomentInputs

/-! Generate larger posets by extending smaller ones with a new point.
Both its strict predecessor set and the complement of its successor set
are ideals. Only containment and transitivity through the new point remain. -/
namespace T21.MomentFast
open T21.MomentInputs T21.Pivot T21.Marked

variable {n : Nat}

def every : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n+1, p => p 0 && every n (fun i => p i.succ)

theorem every_ok (n : Nat) (p : Fin n → Bool) :
    every n p = true ↔ ∀ i, p i = true := by
  induction n with
  | zero => exact iff_of_true rfl fun i => Fin.elim0 i
  | succ n ih =>
    rw [every, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h,g⟩ i
      induction i using Fin.cases with
      | zero => exact h
      | succ i => exact g i
    · exact fun f => ⟨f 0, fun i => f i.succ⟩

theorem negBool (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide

def checkIdeal (r : Matrix n) (d : Mask n) :=
  every n fun x => d x || every n fun y => !(d y && r x y)

theorem checkIdeal_ok (r : Matrix n) (d : Mask n) :
    checkIdeal r d = true ↔ closed r d := by
  simp only [checkIdeal, every_ok, Bool.or_eq_true, negBool, Bool.and_eq_true]
  unfold closed
  constructor
  · intro h x y e d
    exact (h x).resolve_right (fun u => u y ⟨d,e⟩)
  · intro h x
    by_cases e : d x = true
    · exact .inl e
    · exact .inr fun y z => e (h x y z.2 z.1)

def lowerSets (r : Matrix n) := (masks n).items.filter (checkIdeal r)

theorem mem_lower (r : Matrix n) (d : Mask n) :
    d ∈ lowerSets r ↔ closed r d := by
  simp [lowerSets, (masks n).all, checkIdeal_ok]

def extend (r : Matrix n) (d z : Mask n) : Matrix (n+1) :=
  Fin.cases (motive := fun _ => Mask (n+1))
    (Fin.cases (motive := fun _ => Bool) false (fun j => !(z j)))
    (fun i => Fin.cases (motive := fun _ => Bool) (d i) (r i))

def allowed (r : Matrix n) (d z : Mask n) : Bool :=
  every n fun x => !d x || (z x && every n fun y => z y || r x y)

theorem allowed_ok (r : Matrix n) (d z : Mask n) :
    allowed r d z = true ↔
      ∀ x, d x = true → z x = true ∧ ∀ y, z y ≠ true → r x y = true := by
  simp only [allowed, every_ok, Bool.or_eq_true, negBool, Bool.and_eq_true]
  constructor
  · intro h x hx
    obtain ⟨u,v⟩ := (h x).resolve_left (fun e => e hx)
    exact ⟨u,fun y h => (v y).resolve_left h⟩
  · intro h x
    by_cases e : d x = true
    · exact .inr ⟨(h x e).1, fun y => Classical.or_iff_not_imp_left.mpr ((h x e).2 y)⟩
    · exact .inl e

theorem extend_ok (r : Matrix n) (d z : Mask n) :
    valid (extend r d z) ↔ valid r ∧ closed r d ∧ closed r z ∧ allowed r d z = true := by
  rw [allowed_ok]
  have nz (y : Fin n) : extend r d z 0 y.succ = true ↔ z y ≠ true :=
    by change (!z y) = true ↔ _; simp
  constructor
  · rintro ⟨a,b⟩
    refine ⟨⟨fun x => a x.succ, fun x y w => b x.succ y.succ w.succ⟩,
      fun x y => b x.succ y.succ 0, ?_, ?_⟩
    · intro x y xy zy
      exact Classical.byContradiction fun ne =>
        (nz y).mp (b 0 x.succ y.succ ((nz x).mpr ne) xy) zy
    · intro x dx
      exact ⟨Classical.byContradiction fun ne =>
        a 0 (b 0 x.succ 0 ((nz x).mpr ne) dx),
        fun y ne => b x.succ 0 y.succ dx ((nz y).mpr ne)⟩
  · rintro ⟨⟨a,b⟩,c,g,h⟩
    constructor
    · intro x
      induction x using Fin.cases with
      | zero => exact Bool.false_ne_true
      | succ i => exact a i
    · intro x y w
      induction x using Fin.cases <;> induction y using Fin.cases <;>
        induction w using Fin.cases <;> intro p q
      · exact p
      · exact q
      · exact False.elim ((nz _).mp p (h _ q).1)
      · exact (nz _).mpr fun t => (nz _).mp p (g _ _ q t)
      · exact p
      · exact (h _ p).2 _ ((nz _).mp q)
      · exact c _ _ p q
      · exact b _ _ _ p q

def extensions (r : Matrix n) :=
  let ds := lowerSets r
  ds.flatMap fun d => (ds.filter (allowed r d)).map (extend r d)

def generate : (n : Nat) → List (Matrix n)
  | 0 => [Fin.elim0]
  | n+1 => (generate n).flatMap extensions

theorem mem_gen (n : Nat) (r : Matrix n) : r ∈ generate n ↔ valid r := by
  induction n with
  | zero =>
    exact iff_of_true (List.mem_singleton.mpr (funext fun i => Fin.elim0 i))
      ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    simp only [generate, extensions, List.mem_flatMap, List.mem_map, List.mem_filter, ih,
      mem_lower]
    constructor
    · rintro ⟨u,hu,d,hd,z,⟨hz,h⟩,rfl⟩
      exact (extend_ok _ _ _).mpr ⟨hu,hd,hz,h⟩
    · intro h
      let u : Matrix n := fun i j => r i.succ j.succ
      let d : Mask n := fun i => r i.succ 0
      let z : Mask n := fun j => !r 0 j.succ
      have e : extend u d z = r := by
        funext i j
        induction i using Fin.cases <;> induction j using Fin.cases
        · exact (Bool.eq_false_iff.mpr (h.1 0)).symm
        · exact Bool.not_not _
        · rfl
        · rfl
      obtain ⟨p,q,s,t⟩ := (extend_ok u d z).mp (e.symm ▸ h)
      exact ⟨u,p,d,q,z,⟨s,t⟩,e⟩

private theorem distinct {A B : Type} {xs : List A} (nd : xs.Nodup) (f : A → List B)
    (key : B → A) (h : ∀ a y, y ∈ f a → key y = a)
    (g : ∀ a, (f a).Nodup) : (xs.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun a _ => g a, List.Pairwise.imp ?_ nd⟩
  intro a b ne x hx y hy e
  exact ne ((h a x hx).symm.trans ((congrArg key e).trans (h b y hy)))

theorem generated_nodup (n : Nat) : (generate n).Nodup := by
  induction n with
  | zero => simp [generate]
  | succ n ih =>
    apply distinct ih extensions (fun r i j => r i.succ j.succ)
    · intro r y m
      obtain ⟨d,_,hz⟩ := List.mem_flatMap.mp m
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hz
      rfl
    · intro r
      have hd : (lowerSets r).Nodup := List.Pairwise.filter _ (masks n).unique
      apply distinct hd _ (fun r i => r i.succ 0)
      · intro d y m
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
        rfl
      · intro d
        apply List.pairwise_map.mpr
        apply List.Pairwise.imp _ (List.Pairwise.filter (allowed r d) hd)
        intro a b ne e
        apply ne; funext j
        have t := congrFun (congrFun e 0) j.succ
        change (!a j) = (!b j) at t
        simpa using t

def compute (n k : Nat) := ((generate n).map fun r => (lowerSets r).length ^ k).sum


theorem lower_eq (r : Matrix n) : (lowerSets r).length = idealCount r := by
  unfold lowerSets idealCount
  congr 1
  apply List.filter_congr
  intro u _
  apply Bool.eq_iff_iff.mpr
  rw [checkIdeal_ok, decide_eq_true_eq]

noncomputable def validMatrices (n : Nat) : Enumeration {r : Matrix n // valid r} where
  items := (generate n).attachWith valid (fun r m => (mem_gen n r).mp m)
  all r := (List.mem_attachWith _ _).mpr ((mem_gen _ _).mpr r.property)
  unique := by
    have gen (ys : List (Matrix n)) (H : ∀ x, x ∈ ys → valid x) (nd : ys.Nodup) :
        (ys.attachWith valid H).Nodup := by
      induction ys with
      | nil => simp
      | cons x ys ih =>
        obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
        rw [List.attachWith_cons, List.nodup_cons]
        exact ⟨fun m => fresh ((List.mem_attachWith _ _).mp m), ih _ tail⟩
    exact gen _ _ (generated_nodup n)

theorem bare_matrices (n : Nat) :
    (validMatrices n).items.map Subtype.val = generate n := by
  have h (l : List (Matrix n)) (u : ∀ x, x ∈ l → valid x) :
      (l.attachWith valid u).map Subtype.val = l := by
    induction l with
    | nil => rfl
    | cons _ _ ih => rw [List.attachWith_cons, List.map_cons, ih]
  exact h _ _

theorem compute_eq (n k : Nat) : moment n k = compute n k := by
  let os := Enumeration.transport (encode n) (validMatrices n)
  let ds := Enumeration.sigma os (fun R => vectors (ideals R) k)
  rw [← moment_size, Enumeration.same_size (decorated n k) ds]
  unfold ds
  rw [Enumeration.sigma_size]
  simp only [vectors_size]
  unfold compute
  rw [← bare_matrices n]
  change (((validMatrices n).items.map (encode n).invFun).map _).sum = _
  simp only [List.map_map, Function.comp_def, idealCount_eq, lower_eq]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem four : moment 4 17 = T21.Arithmetic.g21 4 := by
  rw [compute_eq]
  decide +kernel

end T21.MomentFast
