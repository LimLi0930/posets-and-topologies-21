/-
The five-anchor identity, in integer arithmetic. All indices can live in
an arbitrary type. No enumeration of orders or precomputed data is used.
The auxiliary isolated label is part of the indexing type.
-/
import Init

namespace T21.Anchor

variable {α : Type}

/-- A strict order encoded by its skew sign matrix. -/
structure Order (α : Type) where
  s : α → α → Int
  skew : ∀ i j, s i j = -s j i
  upper : ∀ i j, s i j ≤ 1
  transitive : ∀ i j k, s i j = 1 → s j k = 1 → s i k = 1

variable (P : Order α)

theorem lower (i j : α) : -1 ≤ P.s i j := by
  have := P.skew i j
  have := P.upper j i
  omega

theorem diagonal (i : α) : P.s i i = 0 := by
  have := P.skew i i
  omega

def t (i j k : α) : Int := P.s i j + P.s j k + P.s k i

theorem rotate (i j k : α) : t P i j k = t P j k i := by
  unfold t
  omega

theorem flip (i j k : α) : t P i j k = -t P i k j := by
  unfold t
  have := P.skew i j
  have := P.skew j k
  have := P.skew k i
  omega

theorem triangle (i j k : α) : t P i j k ≤ 1 := by
  unfold t
  have := P.upper i j
  have := P.upper j k
  have := P.upper k i
  have := P.skew i k
  have := P.skew j i
  have := P.skew k j
  have := P.transitive i j k
  have := P.transitive j k i
  have := P.transitive k i j
  omega

theorem cocycle (r i j k : α) :
    t P r i j + t P r j k + t P r k i = t P i j k := by
  unfold t
  have := P.skew r i
  have := P.skew r j
  have := P.skew r k
  omega

def reanchor (r : α) : Order α where
  s := t P r
  skew := flip P r
  upper := triangle P r
  transitive := by
    intro i j k hij hjk
    have := cocycle P r i j k
    have := triangle P i j k
    have := triangle P r i k
    have := flip P r k i
    omega

@[simp] theorem t_reanchor (r i j k : α) :
    t (reanchor P r) i j k = t P i j k := cocycle P r i j k

@[simp] theorem isolated (r j : α) : t P r r j = 0 := by
  unfold t
  have := diagonal P r
  have := P.skew r j
  omega

/-- Twice the weight on the two extra labels. A common predecessor
has sign -1, a common successor +1, and a common incomparable 0. -/
def score (a b : Int) : Int :=
  if a = b then 2 else if a = 0 ∨ b = 0 then -1 else -4

theorem score_symm (a b : Int) : score a b = score b a := by
  unfold score
  simp only [eq_comm, or_comm]

/-- Doubled contribution at anchor r for the ordered pair x,y,
with the two other labels u,v. Zero if any relation disqualifies it. -/
def weight (x y r u v : α) : Int :=
  if t P r x y = 0 ∧ t P r x u = t P r y u ∧ t P r x v = t P r y v
  then score (t P r x u) (t P r x v) else 0

theorem weight_symm (x y r u v : α) :
    weight P x y r u v = weight P x y r v u := by
  unfold weight
  rw [score_symm (t P r x u)]
  split <;> split <;> omega

private theorem weight_normal (x y r u v : α) :
    weight P x y r u v =
    if t P r x y = 0 ∧ t P u x y = 0 ∧ t P v x y = 0
    then score (t P r x u) (t P r x v) else 0 := by
  have h (w : α) : t P r x y + t P r y w - t P r x w = t P w x y := by
    have := cocycle P r x y w
    have := flip P r w x
    have := rotate P w x y
    omega
  have := h u
  have := h v
  unfold weight
  split <;> split <;> omega

private theorem score_cycle (a b c : Int)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1)
    (hs : -1 ≤ a+b+c ∧ a+b+c ≤ 1) :
    score a (-c) + score b (-a) + score c (-b) =
      if a = 0 ∧ b = 0 ∧ c = 0 then 6 else 0 := by
  have small (z : Int) (hz : -1 ≤ z ∧ z ≤ 1) : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases small a ha with rfl | rfl | rfl <;>
    rcases small b hb with rfl | rfl | rfl <;>
    rcases small c hc with rfl | rfl | rfl <;> first | decide | omega

/-- Indicator of the four-point antichain in the order with r isolated. -/
def flat (x y r u v : α) : Int :=
  if t P r x y = 0 ∧ t P r x u = 0 ∧ t P r x v = 0 ∧
     t P r y u = 0 ∧ t P r y v = 0 ∧ t P r u v = 0 then 1 else 0

/-- Local cancellation for each fixed ordered pair among the five labels. -/
theorem five_anchor (x y r u v : α) :
    weight P x y r u v + weight P x y u v r + weight P x y v r u =
    6 * flat P x y r u v := by
  have h (i j k : α) : -1 ≤ t P i j k ∧ t P i j k ≤ 1 := by
    have := triangle P i k j
    have := triangle P i j k
    have := flip P i j k
    omega
  have cycle := score_cycle (t P r x u) (t P u x v) (t P v x r)
    (h r x u) (h u x v) (h v x r) (by
      have := cocycle P x r u v
      have := flip P x r u
      have := flip P x u v
      have := flip P x v r
      have := rotate P r x u
      have := rotate P u x v
      have := rotate P v x r
      have := h r u v
      omega)
  have rev (i j : α) : t P i x j = -t P j x i := by
    rw [flip P i x j, rotate P i j x]
  rw [weight_normal, weight_normal, weight_normal,
      rev r v, rev u r, rev v u]
  have rel (w : α) : t P r x y + t P r y w - t P r x w = t P w x y := by
    have := cocycle P r x y w
    have := flip P r w x
    have := rotate P w x y
    omega
  have := rel u
  have := rel v
  have := cocycle P r x u v
  have := flip P r v x
  have := rev r v
  have := rev u v
  have := rotate P v x u
  unfold flat
  by_cases ok : t P r x y = 0 ∧ t P u x y = 0 ∧ t P v x y = 0
  · rw [if_pos ok, if_pos (by exact ⟨ok.2.1, ok.2.2, ok.1⟩),
        if_pos (by exact ⟨ok.2.2, ok.1, ok.2.1⟩), cycle]
    split <;> split <;> omega
  · rw [if_neg ok, if_neg (by omega), if_neg (by omega)]
    split <;> omega


/- Reindex the sum over orders themselves. A chart selects the isolated
label r. The involution below reanchors at u and interchanges r and u. -/

def Chart (α : Type) (r : α) := {Q : Order α // ∀ i, Q.s r i = 0}

variable [DecidableEq α]

def sw (r u i : α) : α := if i = r then u else if i = u then r else i
@[simp] theorem sw_left (r u : α) : sw r u r = u := by simp [sw]
@[simp] theorem sw_right (r u : α) : sw r u u = r := by
  by_cases h : u = r <;> simp [sw, h]
@[simp] theorem sw_twice (r u i : α) : sw r u (sw r u i) = i := by
  by_cases h : i = r
  · rw [h, sw_left, sw_right]
  by_cases g : i = u
  · rw [g, sw_right, sw_left]
  simp [sw, h, g]

def pull (f : α → α) : Order α where
  s i j := P.s (f i) (f j)
  skew i j := P.skew (f i) (f j)
  upper i j := P.upper (f i) (f j)
  transitive i j k := P.transitive (f i) (f j) (f k)

variable {r : α}

def change (u : α) (Q : Chart α r) : Chart α r :=
  ⟨pull (reanchor Q.val u) (sw r u), by
    intro i
    change t Q.val u (sw r u r) (sw r u i) = 0
    rw [sw_left, isolated]⟩

theorem relabeled (u : α) (Q : Chart α r) (i j k : α) :
    t (change u Q).val i j k =
    t Q.val (sw r u i) (sw r u j) (sw r u k) :=
  cocycle Q.val u _ _ _

omit [DecidableEq α] in
theorem original (Q : Chart α r) (i j : α) : t Q.val r i j = Q.val.s i j := by
  unfold t
  have hv : ∀ a, Q.val.s r a = 0 := Q.property
  have := Q.val.skew j r
  have := hv i
  have := hv j
  omega

theorem change_twice (u : α) (Q : Chart α r) : change u (change u Q) = Q := by
  apply Subtype.ext
  have ext : ∀ A B : Order α, A.s = B.s → A = B := by
    rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ h
    cases h
    rfl
  apply ext
  funext i j
  change t (change u Q).val u (sw r u i) (sw r u j) = Q.val.s i j
  rw [relabeled, sw_right, sw_twice, sw_twice, original]

private theorem unchanged {i u : α} (a : i ≠ r) (b : i ≠ u) :
    sw r u i = i := by simp [sw, a, b]

theorem change_weight (x y u v : α) (Q : Chart α r)
    (xr : x ≠ r) (xu : x ≠ u) (yr : y ≠ r) (yu : y ≠ u)
    (vr : v ≠ r) (vu : v ≠ u) :
    weight (change u Q).val x y r u v = weight Q.val x y u r v := by
  simp only [weight, relabeled, sw_left, sw_right,
    unchanged xr xu, unchanged yr yu, unchanged vr vu]

private theorem sum_perm {β : Type} {xs ys : List β} (f : β → Int)
    (p : xs.Perm ys) : (xs.map f).sum = (ys.map f).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

/-- Summation is invariant under an involution on an exhaustive enumeration.
The enumeration must list every element exactly once. -/
private theorem reindex {β : Type} [DecidableEq β]
    (xs : List β) (once : ∀ b, xs.count b = 1)
    (g : β → β) (invol : ∀ b, g (g b) = b) (f : β → Int) :
    (xs.map (fun b => f (g b))).sum = (xs.map f).sum := by
  have cnt (ys : List β) (b : β) : (ys.map g).count b = ys.count (g b) := by
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      have e : g a = b ↔ a = g b := by
        constructor
        · intro h; rw [← h, invol]
        · intro h; rw [h, invol]
      simp only [List.map_cons, List.count_cons, ih, beq_iff_eq, e]
  have perm : (xs.map g).Perm xs := List.perm_iff_count.mpr (by
    intro b; rw [cnt, once, once])
  simpa only [List.map_map, Function.comp_def] using sum_perm f perm

/-- Summed, fixed-label version of the antichain identity. For each
ordered x,y and remaining unordered u,v, the sum of doubled weights is
twice the number of orders where x,y,u,v form an antichain. -/
theorem fixed_pair [DecidableEq (Chart α r)] (xs : List (Chart α r))
    (once : ∀ Q, xs.count Q = 1) (x y u v : α)
    (xr : x ≠ r) (xu : x ≠ u) (xv : x ≠ v)
    (yr : y ≠ r) (yu : y ≠ u) (yv : y ≠ v)
    (ur : u ≠ r) (vr : v ≠ r) (uv : u ≠ v) :
    (xs.map fun Q => weight Q.val x y r u v).sum =
      2 * (xs.map fun Q => flat Q.val x y r u v).sum := by
  let w := fun (Q : Chart α r) => weight Q.val x y r u v
  let b := fun (Q : Chart α r) => flat Q.val x y r u v
  have triple (ys : List (Chart α r)) :
      (ys.map w).sum + (ys.map fun Q => w (change u Q)).sum +
      (ys.map fun Q => w (change v Q)).sum = 6 * (ys.map b).sum := by
    induction ys with
    | nil => rfl
    | cons Q ys ih =>
      have hu : w (change u Q) = weight Q.val x y u v r :=
        (change_weight x y u v Q xr xu yr yu vr (Ne.symm uv)).trans
          (weight_symm Q.val x y u r v)
      have hv : w (change v Q) = weight Q.val x y v r u :=
        (weight_symm (change v Q).val x y r u v).trans
          (change_weight x y v u Q xr xv yr yv ur uv)
      have loc : w Q + w (change u Q) + w (change v Q) = 6 * b Q := by
        rw [hu, hv]; exact five_anchor Q.val x y r u v
      simp only [List.map_cons, List.sum_cons]
      omega
  have h := triple xs
  rw [reindex xs once (change u) (change_twice u) w,
      reindex xs once (change v) (change_twice v) w] at h
  change (xs.map w).sum = 2 * (xs.map b).sum
  omega

/-- Sum over the twelve ordered pairs of a given four-element set. In each
term the remaining two labels are unordered by weight_symm. -/
def fourWeights (xs : List (Chart α r)) (a b c d : α) : Int :=
  let W := fun x y u v => (xs.map fun Q => weight Q.val x y r u v).sum
  W a b c d +
  W a c b d +
  W a d b c +
  W b a c d +
  W b c a d +
  W b d a c +
  W c a b d +
  W c b a d +
  W c d a b +
  W d a b c +
  W d b a c +
  W d c a b

theorem fixed_four [DecidableEq (Chart α r)] (xs : List (Chart α r))
    (once : ∀ Q, xs.count Q = 1) (a b c d : α)
    (ar : a ≠ r) (br : b ≠ r) (cr : c ≠ r) (dr : d ≠ r)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    fourWeights xs a b c d = 24 * (xs.map fun Q => flat Q.val a b r c d).sum := by
  have sym (x y : α) (Q : Chart α r) :
      t Q.val r y x = 0 ↔ t Q.val r x y = 0 := by
    have := flip Q.val r y x
    omega
  simp only [fourWeights]
  rw [
    fixed_pair xs once a b c d ar ac ad br bc bd cr dr cd,
    fixed_pair xs once a c b d ar ab ad cr bc.symm cd br dr bd,
    fixed_pair xs once a d b c ar ab ac dr bd.symm cd.symm br cr bc,
    fixed_pair xs once b a c d br bc bd ar ac ad cr dr cd,
    fixed_pair xs once b c a d br ab.symm bd cr ac.symm cd ar dr ad,
    fixed_pair xs once b d a c br ab.symm bc dr ad.symm cd.symm ar cr ac,
    fixed_pair xs once c a b d cr bc.symm cd ar ab ad br dr bd,
    fixed_pair xs once c b a d cr ac.symm cd br ab.symm bd ar dr ad,
    fixed_pair xs once c d a b cr ac.symm bc.symm dr ad.symm bd.symm ar br ab,
    fixed_pair xs once d a b c dr bd.symm cd.symm ar ab ac br cr bc,
    fixed_pair xs once d b a c dr ad.symm cd.symm br ab.symm bc ar cr ac,
    fixed_pair xs once d c a b dr ad.symm bd.symm cr ac.symm bc.symm ar br ab]
  simp only [flat, sym a b, sym a c, sym a d, sym b c, sym b d, sym c d,
    and_assoc, and_left_comm, and_comm]
  omega

end T21.Anchor
