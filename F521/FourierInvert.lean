module
public import F521.FourierProduct
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory Finset Real
noncomputable section
namespace Erdos521
namespace Words

lemma atom_zero {a : ℝ} (ha : ∃ z : ℤ, a = 2*z) :
    (∫ x in -(π/2)..π/2, spin a x) = if a = 0 then (π:ℂ) else 0 := by
  split
  · next h =>
    subst a
    simp [spin, intervalIntegral.integral_const,Complex.real_smul]
  · next h =>
    obtain ⟨z,hz⟩ := ha
    unfold spin
    rw [integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero)]
    have e : (a:ℂ) * Complex.I * ↑(π/2:ℝ) =
        (a:ℂ) * Complex.I * ↑(-(π/2):ℝ) + (z:ℂ) * (2 * (π:ℂ) * Complex.I) := by
      rw [hz]
      push_cast
      ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,mul_one,sub_self,zero_div]

def double (f : ℝ → ℝ → ℂ) :=
  ∫ x in -(π/2)..π/2, ∫ y in -(π/2)..π/2, f x y

lemma add_double {ι : Type} [Fintype ι] (F : ι → ℝ → ℝ → ℂ)
    (hc : ∀ i, Continuous (F i).uncurry) :
    double (fun x y => ∑ i, F i x y) = ∑ i, double (F i) := by
  have h₁ (x : ℝ) : (∫ y in -(π/2)..π/2, ∑ i, F i x y) =
      ∑ i, ∫ y in -(π/2)..π/2, F i x y := by
    apply intervalIntegral.integral_finsetSum
    intro i _
    have h : Continuous (F i x) := (hc i).comp (continuous_const.prodMk continuous_id)
    exact h.intervalIntegrable _ _
  unfold double
  simp_rw [h₁]
  apply intervalIntegral.integral_finsetSum
  intro i _
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (hc i) _ _).intervalIntegrable _ _

lemma extract (k : ℕ) (u v : ℝ) (τ : Signs) :
    double (packet k u v (W τ k) (S τ k)) =
    (↑(π^2 * exp (u*W τ k+v*S τ k) *
    rademacherMeasure.real {ω | W ω k = W τ k ∧ S ω k = S τ k}):ℂ) := by
  classical
  let F : Word k → ℝ → ℝ → ℂ := fun f x y =>
    (weight k:ℂ) * wave u v (W τ k) (S τ k) (W (lift f) k) (S (lift f) k) x y
  have hc (f : Word k) : Continuous (F f).uncurry := by
    unfold F Function.uncurry wave spin
    fun_prop
  rw [show packet k u v (W τ k) (S τ k) = (fun x y => ∑ f, F f x y) from rfl,
    add_double F hc, atoms, Complex.ofReal_mul, Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro f _
  unfold double F wave
  simp only [← mul_assoc]
  simp_rw [intervalIntegral.integral_const_mul,atom_zero (gapS (lift f) τ k)]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    atom_zero (gapW (lift f) τ k)]
  by_cases ha : W (lift f) k = W τ k <;> by_cases hb : S (lift f) k = S τ k <;>
    simp [sub_eq_zero, ha,hb,which] ; ring

lemma ordered : -(π/2) ≤ π/2 := by linarith [pi_pos]

lemma norm_double (f : ℝ → ℝ → ℂ) (h : Continuous f.uncurry) :
    ‖double f‖ ≤ ∫ x in -(π/2)..π/2, ∫ y in -(π/2)..π/2, ‖f x y‖ := by
  apply le_trans (intervalIntegral.norm_integral_le_integral_norm ordered)
  apply intervalIntegral.integral_mono_on ordered
  · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      h _ _).norm.intervalIntegrable _ _
  · have hc : Continuous (Function.uncurry (fun x y => ‖f x y‖)) := h.norm
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hc _ _).intervalIntegrable _ _
  · intro x _
    exact intervalIntegral.norm_integral_le_integral_norm ordered

end Words

open Words in
theorem invert_bound : InversionBound := by
  intro k w s u v
  rcases Set.eq_empty_or_nonempty {ω | W ω k = w ∧ S ω k = s} with he|⟨τ,hw,hs⟩
  · rw [he,measureReal_empty,mul_zero]
    apply intervalIntegral.integral_nonneg ordered
    intro x _
    apply intervalIntegral.integral_nonneg ordered
    intro y _
    exact prod_nonneg (fun _ _ => norm_nonneg _)
  · subst w; subst s
    have hc : Continuous (packet k u v (W τ k) (S τ k)).uncurry := by
      unfold packet Function.uncurry wave spin
      fun_prop
    have ht := norm_double _ hc
    rw [extract,Complex.norm_real, Real.norm_of_nonneg (by positivity)] at ht
    simp_rw [packet_norm] at ht
    exact ht
end Erdos521
