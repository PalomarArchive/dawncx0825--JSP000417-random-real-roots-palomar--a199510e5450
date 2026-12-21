module
public import F521.FourierDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

open Finset Real
noncomputable section
namespace Erdos521
set_option maxHeartbeats 650000

def friction (m : ℕ) (x y : ℝ) := ∑ j ∈ range m, Real.sin (x*j+y)^2

lemma small_sine {t : ℝ} (h : |t| ≤ π/2) : |t|/2 ≤ |sin t| := by
  have h' : 1/2 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four]
  linarith [mul_le_mul_of_nonneg_right h' (abs_nonneg t),mul_abs_le_abs_sin h]

lemma sine_gap (a b : ℝ) : |sin (a-b)| ≤ |sin a| + |sin b| := by
  rw [sin_sub]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  nlinarith [abs_cos_le_one a,abs_cos_le_one b,abs_nonneg (sin a),abs_nonneg (sin b)]

lemma step_size {m : ℕ} (hm : 100 ≤ (m:ℝ)) {x : ℝ}
    (hx : |x| ≤ π/2) (hi : 0.02 ≤ (m:ℝ)*|x|) :
    ∃ d : ℕ, 2*d ≤ m ∧ 0.002 ≤ |sin (x*d)| := by
  by_cases big : 0.004 ≤ |x|
  · exact ⟨1,by have : 100 ≤ m := (by exact_mod_cast hm); omega,
      by rw [Nat.cast_one,mul_one]; linarith [small_sine hx]⟩
  have hp : 0 < |x| := lt_of_le_of_ne (abs_nonneg x) (by intro h; rw [← h] at hi; linarith)
  let d := ⌈0.004 / |x|⌉₊
  have lo : 0.004 ≤ d*|x| := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have up : (d:ℝ)*|x| < 0.008 := by
    have h : (d:ℝ) - 1 < 0.004 / |x| := by
      have := Nat.ceil_lt_add_one (show 0 ≤ 0.004 / |x| by positivity)
      unfold d
      linarith
    linarith [(lt_div_iff₀ hp).mp h]
  refine ⟨d,?_,?_⟩
  · have : (2:ℝ)*d ≤ m := le_of_mul_le_mul_right (by linarith) hp
    exact_mod_cast this
  · rw [mul_comm] at lo up
    have h : |x*d| = |x| * d := by simp [abs_mul]
    linarith [small_sine (t := x*d) (by linarith [pi_gt_three])]

lemma moved {m d : ℕ} (hd : 2*d ≤ m) (x y : ℝ) :
    (m:ℝ)/2 * sin (x*d)^2 ≤ 4*friction m x y := by
  let f : ℕ → ℝ := fun j => sin (x*j+y)^2
  have pos (j) : 0 ≤ f j := sq_nonneg _
  have pt (j : ℕ) : sin (x*d)^2 ≤ 2*(f (d+j) + f j) := by
    let a := x*((d+j:ℕ):ℝ)+y
    let b := x*j+y
    have he : a-b = x*d := by unfold a b; push_cast; ring
    have h := sine_gap a b
    rw [he] at h
    change sin (x*d)^2 ≤ 2*(sin a ^ 2 + sin b ^ 2)
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h'
    nlinarith [sq_nonneg (|sin a|-|sin b|),sq_abs (sin a),sq_abs (sin b)]
  have a := sum_le_sum (s:=range (m-d)) (fun i _ => pt i)
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_add_distrib] at a
  have b := sum_range_add f d (m-d)
  rw [Nat.add_sub_of_le (by omega)] at b
  have c := sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le m d))
    (fun j _ _ => pos j)
  have e : (m:ℝ)/2 ≤ ((m-d:ℕ):ℝ) := by
    have : m ≤ 2*(m-d) := by omega
    have : (m:ℝ) ≤ 2*((m-d:ℕ):ℝ) := by exact_mod_cast this
    linarith
  change _ ≤ 4*∑ j ∈ range m, f j
  linarith only [a,b,c,sum_nonneg (s:=range d) (fun j _ => pos j),
    mul_le_mul_of_nonneg_right e (sq_nonneg (sin (x*d)))]

lemma quadratic (m : ℕ) (x y : ℝ) :
    (∑ j ∈ range m, (x*j+y)^2) =
      (m:ℝ)*(y+(m-1)*x/2)^2 + (m^3-(m:ℝ))*x^2/12 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih]; push_cast; ring

lemma near_sine {t : ℝ} (h : |t| ≤ 0.08) : 0.995*t^2 ≤ sin t ^ 2 := by
  have e : |t|^2 ≤ 0.08^2 := by gcongr
  have d : 0.998*|t| ≤ |sin t| := by
    linarith [abs_sub_sin_le t,abs_sub_abs_le_abs_sub t (sin t),
      mul_le_mul_of_nonneg_right e (abs_nonneg t),abs_nonneg t]
  have k := pow_le_pow_left₀ (by positivity) d 2
  rw [mul_pow,sq_abs,sq_abs] at k
  linarith [sq_nonneg t]

theorem arcs {m : ℕ} (hm : 100 ≤ (m:ℝ)) {x y : ℝ}
    (hx : |x| ≤ π/2) (hy : |y| ≤ π/2) :
    (m:ℝ)/10000000 ≤ friction m x y ∨
    0.041*(m:ℝ)^3*x^2 + 0.495*m*(y+(m-1)*x/2)^2 ≤ 0.499*friction m x y := by
  by_cases hi : 0.02 ≤ (m:ℝ)*|x|
  · obtain ⟨d,hd,h⟩ := step_size hm hx hi
    have h' : 0.002^2 ≤ sin (x*d)^2 := by
      rw [← sq_abs (sin (x*d))]; exact pow_le_pow_left₀ (by norm_num) h _
    left
    linarith [moved hd x y,mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α:=ℝ) m)]
  have step (j : ℕ) (hj : j ∈ range m) : |x*j| ≤ 0.02 := by
    rw [abs_mul, Nat.abs_cast]
    have : (j:ℝ) ≤ m := by exact_mod_cast (mem_range.mp hj).le
    linarith [mul_le_mul_of_nonneg_right this (abs_nonneg x)]
  by_cases h : 0.06 ≤ |y|
  · left
    have pt (j) (hj : j ∈ range m) : 1/10000000 ≤ sin (x*j+y)^2 := by
      have e := abs_sin_sub_sin_le (x*j+y) y
      rw [add_sub_cancel_right] at e
      have d := abs_sub_abs_le_abs_sub (sin y) (sin (x*j+y))
      rw [abs_sub_comm (sin y)] at d
      have a : 0.01 ≤ |sin (x*j+y)| := by linarith [small_sine hy,step j hj]
      nlinarith [sq_abs (sin (x*j+y))]
    have u := sum_le_sum pt
    rw [sum_const,card_range,nsmul_eq_mul] at u
    unfold friction
    linarith
  · right
    have z := sum_le_sum (s:=range m) (fun j hj =>
      near_sine (t:=x*j+y) (by linarith [step j hj,abs_add_le (x*j) y]))
    rw [← mul_sum,quadratic] at z
    have r : 10000*(m:ℝ) ≤ (m:ℝ)^3 := by
      nlinarith [mul_le_mul_of_nonneg_left (show (10000:ℝ) ≤ (m:ℝ)^2 by nlinarith) (Nat.cast_nonneg (α:=ℝ) m)]
    unfold friction
    linarith only [z,mul_le_mul_of_nonneg_right r (sq_nonneg x),
      show 0 ≤ (m:ℝ)^3*x^2 by positivity,
      show 0 ≤ (m:ℝ)*(y+(m-1)*x/2)^2 by positivity]
end Erdos521
