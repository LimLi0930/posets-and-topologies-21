import MomentFive

/-!
# Downward recovery of the upper layers

The equation for k marked minima has diagonal coefficient one. Subtracting
the contributions of larger layers gives a recursion that needs only
orders on at most n-k labels. The final six entries for n = 21 are proved
using the small moment computations without evaluating any larger orders.
-/
namespace T21.HighLayers

open T21.Layers
open T21.Arithmetic (binom sumBelow)

private theorem split (f : Nat → Nat) (m : Nat) :
    sumBelow f (m+1) = f 0 + sumBelow (fun i => f (i+1)) m := by
  induction m with
  | zero => simp [sumBelow]
  | succ m ih => rw [sumBelow, ih, sumBelow, Nat.add_assoc]

private theorem diagonal (k : Nat) : binom k k = 1 := by
  simp [binom, Arithmetic.factorial, Nat.div_self (Marked.factorial_pos k)]

/-- Contributions of all layers strictly above k. -/
def higher (n k : Nat) (l : Nat → Nat) :=
  sumBelow (fun i => binom (k+(i+1)) k * l (k+(i+1))) (n-k)

theorem step (n k : Nat) (h : k ≤ n) :
    layer n k + higher n k (layer n) = binom n k * Marked.moment (n-k) k := by
  rw [← Marked.marked_moment n k h, Arithmetic.marked,
      show n+1-k = n-k+1 by omega, split, Nat.add_zero, diagonal, Nat.one_mul]
  rfl

/-- A computable ideal moment using extension by a point for nonempty orders. -/
def evalMoment (m k : Nat) : Nat :=
  match m with
  | 0 => MomentFast.compute 0 k
  | d+1 => MomentFive.next d k

theorem evalMoment_eq (m k : Nat) : evalMoment m k = Marked.moment m k := by
  cases m with
  | zero => exact (MomentFast.compute_eq 0 k).symm
  | succ d => exact (MomentFive.next_eq d k).symm

/-- A depth of n-k+1 suffices, since every recursive call increases k. -/
def recover (n : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, k => binom n k * evalMoment (n-k) k - higher n k (recover n d)

private theorem sum_congr {f g : Nat → Nat} (m : Nat) (h : ∀ i, i < m → f i = g i) :
    sumBelow f m = sumBelow g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sumBelow, sumBelow, ih (fun i hi => h i (by omega)), h m (by omega)]

theorem recover_eq (n d k : Nat) (h : k ≤ n) (hd : n-k < d) :
    recover n d k = layer n k := by
  induction d generalizing k with
  | zero => omega
  | succ d ih =>
    have eq : higher n k (recover n d) = higher n k (layer n) := by
      apply sum_congr
      intro i hi
      rw [ih (k+(i+1)) (by omega) (by omega)]
    rw [recover, eq, evalMoment_eq, ← step n k h, Nat.add_sub_cancel]

def run (n k : Nat) := recover n (n+1-k) k

theorem correct (n k : Nat) (h : k ≤ n) : layer n k = run n k :=
  (recover_eq n _ k h (by omega : n-k < n+1-k)).symm

/-- Verified ideal counts through five labels suffice for these six moments. -/
theorem upper (k : Nat) (lo : 16 ≤ k) (hi : k ≤ 21) :
    Arithmetic.marked 21 (layer 21) k = binom 21 k * Arithmetic.g21 (21-k) := by
  rw [Marked.marked_moment 21 k hi, MomentFive.upper k lo hi]

/-- The triangular equations determine each of the six layers individually. -/
theorem inverted (k : Nat) (lo : 16 ≤ k) (hi : k ≤ 21) :
    layer 21 k = binom 21 k * Arithmetic.invert Arithmetic.g21 (21-k) := by
  have e := (Arithmetic.largeLayers21 (21-k) (by omega)).2.1
  rw [show 21-(21-k) = k by omega] at e
  refine Eq.trans ?_ e
  apply Arithmetic.marked_injective _ lo hi
  intro j a b
  exact (upper j a b).trans (Arithmetic.solution21.upper j (by omega) b).symm

theorem layer16 : layer 21 16 = 30662583797614139558032822515 := by
  rw [inverted 16 (by decide) (by decide)]
  decide +kernel

theorem layer17 : layer 21 17 = 1942440557714773400302515 := by
  rw [inverted 17 (by decide) (by decide)]
  decide +kernel

theorem layer18 : layer 21 18 = 24799482103917642870 := by
  rw [inverted 18 (by decide) (by decide)]
  decide +kernel

theorem layer19 : layer 21 19 = 58212069872670 := by
  rw [inverted 19 (by decide) (by decide)]
  decide +kernel

theorem layer20 : layer 21 20 = 22020075 := by
  rw [inverted 20 (by decide) (by decide)]
  decide +kernel

theorem layer21 : layer 21 21 = 1 := by
  rw [inverted 21 (by decide) (by decide)]
  decide +kernel

theorem six :
    layer 21 16 = 30662583797614139558032822515 ∧
    layer 21 17 = 1942440557714773400302515 ∧
    layer 21 18 = 24799482103917642870 ∧
    layer 21 19 = 58212069872670 ∧
    layer 21 20 = 22020075 ∧
    layer 21 21 = 1 :=
  ⟨layer16, layer17, layer18, layer19, layer20, layer21⟩

end T21.HighLayers

/-- For k at the top of the table the recursion uses at most five labels. -/
theorem T21.FirstLayers.high_layers (n k : Nat) (h : n-5 ≤ k) (hi : k ≤ n) :
    T21.Layers.layer n k = T21.HighLayers.recover n 6 k :=
  (T21.HighLayers.recover_eq n 6 k hi (by omega)).symm
