module
public import F521.FourierNorm
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

open Real MeasureTheory Finset Filter
noncomputable section
namespace Erdos521
set_option maxHeartbeats 700000

lemma bell {b : ℝ} (hb : 0 < b) (d : ℝ) :
    (∫ x in -(π/2)..π/2, exp (-b*(x+d)^2)) ≤ √(π/b) := by
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos] : -(π/2) ≤ π/2)]
  have hi := (integrable_exp_neg_mul_sq hb).comp_add_right d
  refine (setIntegral_le_integral hi (Filter.Eventually.of_forall (fun _ => (exp_pos _).le))).trans ?_
  rw [integral_add_right_eq_self (fun x : ℝ => exp (-b*x^2)) d]
  exact (integral_gaussian b).le

lemma line_bound {A B b d : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hb : 0 < b)
    {g : ℝ → ℝ} (h : ∀ x, |x| ≤ π/2 → g x ≤ A*exp (-b*(x+d)^2) + B) :
    (∫ x in -(π/2)..π/2, g x) ≤ A*√(π/b) + π*B := by
  have hp := pi_pos
  by_cases hi : IntervalIntegrable g volume (-(π/2)) (π/2)
  · have hc : IntervalIntegrable (fun x => A*exp (-b*(x+d)^2)) volume (-(π/2)) (π/2) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hc' : IntervalIntegrable (fun _ => B) volume (-(π/2)) (π/2) := intervalIntegrable_const
    apply (intervalIntegral.integral_mono_on (by linarith : -(π/2) ≤ π/2) hi
      (hc.add hc') (fun x hx => h x (abs_le.mpr hx))).trans
    rw [intervalIntegral.integral_add hc hc',intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul,show π/2 - -(π/2) = π by ring]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (bell hb d) hA) _
  · rw [intervalIntegral.integral_undef hi]
    positivity

lemma area {m : ℕ} (hm : 100 ≤ (m:ℝ)) {u v : ℝ}
    (hu : ∀ j ∈ range m, |u*(j:ℝ)+v| ≤ 0.01) :
    kernelVolume m u v ≤ exp (logSize m u v) *
      (√(π/(0.495*m)) * √(π/(0.041*(m:ℝ)^3)) + π^2*exp (-(m:ℝ)/30000000)) := by
  let L := exp (logSize m u v)
  let B := exp (-(m:ℝ)/30000000)
  have hL : 0 ≤ L := (exp_pos _).le
  have hB : 0 ≤ B := (exp_pos _).le
  have hp : (0:ℝ) < m := by linarith
  unfold kernelVolume
  apply (line_bound (A:=L*√(π/(0.495*m))) (B:=π*(L*B)) (b:=0.041*(m:ℝ)^3) (d:=0)
    (by positivity) (by positivity) (by positivity) ?_).trans
  · unfold L B
    exact le_of_eq (by ring)
  intro x hx
  rw [add_zero]
  apply (line_bound (A:=L*exp (-(0.041*(m:ℝ)^3)*x^2)) (B:=L*B)
    (b:=0.495*m) (d:=((m:ℝ)-1)*x/2) (by positivity) (by positivity) (by positivity) ?_).trans
  · exact le_of_eq (by ring)
  intro y hy
  unfold L B
  exact (wave_bound hm hu hx hy).trans (le_of_eq (by ring))

lemma radical_bound {t : ℝ} (ht : 0 < t) :
    √(π/(0.495*t))*√(π/(0.041*t^3)) ≤ π^2*(2.24/t^2) := by
  have hp := pi_pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  field_simp
  nlinarith [pi_gt_d2]

end Erdos521
