module
public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section


noncomputable section
namespace Erdos521.Cone

/-- Unrestricted one-dimensional transition kernel. -/
def p : ℕ → ℤ → ℝ
  | 0, z => if z = 0 then 1 else 0
  | k+1, z => (p k (z-1) + p k (z+1)) / 2

lemma p_nonneg (k : ℕ) (z : ℤ) : 0 ≤ p k z := by
  induction k generalizing z with
  | zero => simp [p]; split <;> simp
  | succ k ih => rw [p]; exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

lemma p_neg (k : ℕ) (z : ℤ) : p k (-z) = p k z := by
  induction k generalizing z with
  | zero => simp [p]
  | succ k ih =>
    rw [p, p, show -z-1 = -(z+1) by ring, show -z+1 = -(z-1) by ring, ih, ih, add_comm]

lemma ratio (k : ℕ) (i : ℤ) :
    ((k:ℝ) + i + 2) * p k (i+2) = (k - (i:ℝ)) * p k i := by
  induction k generalizing i with
  | zero =>
    simp only [p]
    by_cases h : i+2 = 0
    · have : i = -2 := by omega
      subst i; norm_num
    · by_cases hi : i = 0 <;> simp [h,hi]
  | succ k ih =>
    have a := ih (i-1)
    have b := ih (i+1)
    rw [show i-1+2 = i+1 by omega] at a
    rw [p, p, show i+2-1 = i+1 by omega, show i+2+1 = i+1+2 by omega]
    push_cast at *
    linarith

lemma around (k : ℕ) :
    p (k+1) 0 = p k 1 ∧ p (k+1) 1 = ((k:ℝ)+1)/(k+2) * p k 0 := by
  have h : ((k:ℝ)+2) * p k 2 = k * p k 0 := by simpa using ratio k 0
  constructor
  · rw [p, zero_sub, p_neg, zero_add]; ring
  · rw [p, sub_self, show (1:ℤ)+1=2 by norm_num]
    field_simp
    linarith

def b (j : ℕ) := p (2*j) 0
lemma b_step (j : ℕ) : b (j+1) = ((2:ℝ)*j+1)/(2*j+2) * b j := by
  unfold b
  rw [show 2*(j+1) = 2*j+1+1 by omega, (around _).1, (around _).2]
  push_cast
  rfl

lemma even_zero (j : ℕ) : p (2*j) 1 = 0 := by
  induction j with
  | zero => simp [p]
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+1+1 by omega, (around _).2, (around _).1, ih, mul_zero]

lemma b_wallis (j : ℕ) : ((2:ℝ)*j+1) * b j ^ 2 * Real.Wallis.W j = 1 := by
  induction j with
  | zero => simp [b,p,Real.Wallis.W]
  | succ j ih =>
    rw [b_step, Real.Wallis.W_succ]
    push_cast
    calc
      _ = ((2:ℝ)*j+1) * b j ^ 2 * Real.Wallis.W j := by
        rw [show (2:ℝ)*(j+1)+1 = 2*j+3 by ring]
        field_simp
      _ = _ := ih

lemma b_bounds (j : ℕ) :
    2/Real.pi/((2:ℝ)*j+1) ≤ b j ^ 2 ∧
    b j ^ 2 ≤ 2/Real.pi*(2*j+2)/(2*j+1)^2 ∧
    b j ^ 2 ≤ 1/(2*j+1) := by
  have hw := b_wallis j
  have hj : 0 ≤ ((2:ℝ)*j+1) * b j^2 := by positivity
  have hw1 : 1 ≤ Real.Wallis.W j := by
    clear hw hj
    induction j with
    | zero => simp [Real.Wallis.W]
    | succ j ih =>
      rw [Real.Wallis.W_succ]
      apply one_le_mul_of_one_le_of_one_le ih
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
      nlinarith
  refine ⟨?_,?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_left (Real.Wallis.W_le j) hj
    rw [hw] at hh
    field_simp
    linarith
  · have hh := mul_le_mul_of_nonneg_left (Real.Wallis.le_W j) hj
    rw [hw] at hh
    field_simp at hh ⊢
    linarith
  · have hh := mul_le_mul_of_nonneg_left hw1 hj
    rw [hw, mul_one] at hh
    rwa [le_div_iff₀ (by positivity), mul_comm]

end Erdos521.Cone

noncomputable section
namespace Erdos521.Cone

def point (k : ℕ) (x y : ℤ) := p k (x+y) * p k (x-y)
def tail (k : ℕ) (x y : ℤ) :=
  point k x y + point k (x+1) y + point k x (y+1) + point k (x+1) (y+1)

lemma step_point (k : ℕ) (x y : ℤ) :
    point (k+1) x y = point k (x-1) y/4 + point k x (y-1)/4 +
      point k x (y+1)/4 + point k (x+1) y/4 := by
  simp only [point,p]
  rw [show x-1+y=x+y-1 by omega, show x-1-y=x-y-1 by omega,
    show x+(y-1)=x+y-1 by omega, show x-(y-1)=x-y+1 by omega,
    show x+(y+1)=x+y+1 by omega, show x-(y+1)=x-y-1 by omega,
    show x+1+y=x+y+1 by omega, show x+1-y=x-y+1 by omega]
  ring

lemma step_tail (k : ℕ) (x y : ℤ) :
    tail (k+1) x y = tail k (x-1) y/4 + tail k x (y-1)/4 +
      tail k x (y+1)/4 + tail k (x+1) y/4 := by
  simp only [tail, step_point, sub_add_cancel, add_sub_cancel_right]
  ring

lemma mirror (k : ℕ) (x y : ℤ) :
    point k (-x) y = point k x y ∧ point k x (-y) = point k x y := by
  simp only [point]
  rw [show -x+y=-(x-y) by ring, show -x-y=-(x+y) by ring, p_neg, p_neg,
    show x+ -y=x-y by ring, sub_neg_eq_add]
  constructor <;> ring

lemma fold_tail (k : ℕ) (x y : ℕ) :
    tail (k+1) x y = tail k (↑(x-1 : ℕ)) y/4 + tail k x (↑(y-1 : ℕ))/4 +
      tail k x (↑(y+1 : ℕ))/4 + tail k (↑(x+1 : ℕ)) y/4 := by
  have hx : tail k (x-1) y = tail k (↑(x-1 : ℕ)) y := by
    cases x with
    | zero =>
      simp only [Nat.cast_zero, zero_sub, Nat.zero_sub, tail, neg_add_cancel, zero_add,
        (mirror k _ _).1]
      ring
    | succ => simp
  have hy : tail k x (y-1) = tail k x (↑(y-1 : ℕ)) := by
    cases y with
    | zero =>
      simp only [Nat.cast_zero, zero_sub, Nat.zero_sub, tail, neg_add_cancel, zero_add,
        (mirror k _ _).2]
      ring
    | succ => simp
  rw [step_tail, hx, hy]; push_cast; rfl

end Erdos521.Cone
