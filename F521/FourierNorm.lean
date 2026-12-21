module
public import F521.FourierArc

@[expose] public section

open Real Finset
noncomputable section
namespace Erdos521
set_option maxHeartbeats 650000

lemma osc_sq (r a : ℝ) :
    ‖osc r a‖^2 = cosh r ^ 2 - sin a ^ 2 := by
  have re : (osc r a).re = cosh r * cos a := by
    simp [osc,Complex.div_ofNat_re, Complex.exp_re,cosh_eq]
    ring
  have im : (osc r a).im = sinh r * sin a := by
    simp [osc,Complex.div_ofNat_im,Complex.exp_im,sinh_eq]
    ring
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,re,im]
  have c := congrArg (fun z => cosh r ^ 2 * z) (sin_sq_add_cos_sq a)
  have d := congrArg (fun z => z * sin a ^ 2) (cosh_sq_sub_sinh_sq r)
  linarith only [c,d]

lemma osc_bound (r a : ℝ) (h : |r| ≤ 0.01) :
    ‖osc r a‖ ≤ exp (r^2/2 - 0.499*sin a ^ 2) := by
  have hcos := pow_le_pow_left₀ (cosh_pos r).le (cosh_le_exp_half_sq r) 2
  rw [sq (exp _),←exp_add,add_halves] at hcos
  have hs : r^2 ≤ 0.01^2 := by rw [← sq_abs r]; gcongr
  have e : exp (r^2) ≤ 1.001 := by
    refine (exp_bound_div_one_sub_of_interval (sq_nonneg _) (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1-r^2)]
    linarith
  have he := mul_le_mul_of_nonneg_right (show 0.998*exp (r^2) ≤ 1 by linarith)
    (sq_nonneg (sin a))
  have low := mul_le_mul_of_nonneg_left (add_one_le_exp (-0.998*sin a^2)) (exp_pos (r^2)).le
  rw [←exp_add] at low
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [osc_sq,sq (exp _), ← exp_add,show r^2/2-0.499*sin a^2+(r^2/2-0.499*sin a^2) =
    r^2 + -0.998*sin a^2 by ring]
  linarith only [low,he,hcos]

def logSize (m : ℕ) (u v : ℝ) := ∑ j ∈ range m, (u*j+v)^2/2

lemma wave_bound {m : ℕ} (hm : 100 ≤ (m:ℝ)) {u v : ℝ}
    (hu : ∀ j ∈ range m, |u*(j:ℝ)+v| ≤ 0.01)
    {x y : ℝ} (hx : |x| ≤ π/2) (hy : |y| ≤ π/2) :
    torus m u v x y ≤ exp (logSize m u v) *
      (exp (-(0.041*(m:ℝ)^3)*x^2) * exp (-(0.495*m)*(y+(m-1)*x/2)^2) +
      exp (-(m:ℝ)/30000000)) := by
  have h : torus m u v x y ≤
      ∏ j ∈ range m, exp ((u*j+v)^2/2 - 0.499*sin (x*j+y)^2) :=
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j hj => osc_bound _ _ (hu j hj))
  rw [← Real.exp_sum,sum_sub_distrib,←mul_sum] at h
  apply h.trans
  change exp (logSize m u v - 0.499*friction m x y) ≤ _
  rw [sub_eq_add_neg,exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [←exp_add]
  rcases arcs hm hx hy with l|r
  · apply le_add_of_nonneg_of_le (exp_pos _).le
    apply exp_le_exp.mpr
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  · apply le_add_of_le_of_nonneg _ (exp_pos _).le
    apply exp_le_exp.mpr
    linarith only [r]

end Erdos521
