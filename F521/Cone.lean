module
public import F521.ConeBounds

@[expose] public section


open MeasureTheory Filter
noncomputable section
namespace Erdos521.Cone

lemma start (k : ℕ) : rademacherMeasure.real (path k) =
    p k 0*p k 0 + 2*p k 1*p k 1 + p k 2*p k 0 := by
  rw [← top_path, exact_tail, Nat.cast_zero, diagonal]
  simp

lemma loss_step (k m : ℕ) (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ 2) :
    ((k:ℝ)+1) * (p k i - p k (i+2*m)) ≤ 6*(m:ℝ)^2 * p k i := by
  apply (mass_telescope k i hi m).2.trans
  apply mul_le_mul_of_nonneg_right _ (p_nonneg _ _)
  by_cases hm : m = 0
  · simp [hm]
  have hj : (i:ℝ) ≤ 2 := by exact_mod_cast hi'
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  nlinarith

lemma loss_main (k m : ℕ) :
    rademacherMeasure.real (path k) - rademacherMeasure.real (top k m m)
      ≤ 12*(m:ℝ)^2/((k:ℝ)+1)^2 := by
  have h : ((k:ℝ)+1) * (rademacherMeasure.real (path k) - rademacherMeasure.real (top k m m)) ≤
      6*(m:ℝ)^2 * rademacherMeasure.real (path k) := by
    rw [start, exact_tail, diagonal]
    have h0 := mul_le_mul_of_nonneg_right (loss_step k m 0 le_rfl (by norm_num)) (p_nonneg k 0)
    have h1 := mul_le_mul_of_nonneg_right (loss_step k m 1 (by norm_num) (by norm_num)) (p_nonneg k 1)
    have h2 := mul_le_mul_of_nonneg_right (loss_step k m 2 (by norm_num) le_rfl) (p_nonneg k 0)
    rw [zero_add] at h0
    linarith
  have hh := h.trans (mul_le_mul_of_nonneg_left (crude k) (by positivity))
  field_simp at hh ⊢
  linarith

lemma bad_as_diff (k m : ℕ) : bad k m = path k \ top k m m := by
  ext ω
  simp only [bad,top,Set.mem_ofPred_eq,Set.mem_sdiff]
  rw [← not_le, ← not_le]
  tauto

lemma good_as_top (k m : ℕ) : path k \ bad k m = top k m m := by
  ext ω
  rw [bad_as_diff]
  simp only [top, Set.mem_ofPred_eq,Set.mem_sdiff]
  tauto

lemma path_meas (k : ℕ) : MeasurableSet (path k) := (top_path k) ▸ top_meas k 0 0
lemma bad_meas (k m : ℕ) : MeasurableSet (bad k m) := by
  rw [bad_as_diff]
  exact (path_meas k).diff (top_meas _ _ _)

lemma loss (k m : ℕ) :
    rademacherMeasure.real (bad k m) ≤ 12*(m:ℝ)^2/((k:ℝ)+1)^2 := by
  rw [bad_as_diff,measureReal_sdiff (show top k m m ⊆ path k from fun _ h => h.1) (top_meas _ _ _)]
  exact loss_main k m

lemma upper_all (k : ℕ) : rademacherMeasure.real (path k) ≤ 1.28 / ((k:ℝ)+1) := by
  apply (sharp k).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ Real.pi_pos]
  linarith [Real.pi_gt_d2]

lemma upper : ∀ᶠ (k : ℕ) in atTop, rademacherMeasure.real (path k) ≤ 1.28 / ((k:ℝ)+1) :=
  Eventually.of_forall upper_all

lemma lower_from {k : ℕ} (hk : 200 ≤ k) (m : ℕ) (hm : (m:ℝ)^2 ≤ (k:ℝ)/10000) :
    1.26 / ((k:ℝ)+1) ≤ rademacherMeasure.real (path k \ bad k m) := by
  rw [good_as_top]
  have ha : (1.269:ℝ) ≤ 4/Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_d2]
  have hb := (div_le_div_of_nonneg_right ha (show (0:ℝ) ≤ k+2 by positivity)).trans
    (both_bounds k).1
  have hc : 1.26/((k:ℝ)+1) + 12*(m:ℝ)^2/((k:ℝ)+1)^2 ≤ 1.269/((k:ℝ)+2) := by
    have hk' : (200:ℝ) ≤ k := by exact_mod_cast hk
    have hm' := mul_le_mul_of_nonneg_right hm (show (0:ℝ) ≤ k+2 by positivity)
    field_simp
    nlinarith
  linarith [loss_main k m]

lemma lower : ∀ᶠ (k : ℕ) in atTop, ∀ m : ℕ, (m:ℝ)^2 ≤ (k:ℝ)/10000 →
    1.26 / ((k:ℝ)+1) ≤ rademacherMeasure.real (path k \ bad k m) := by
  filter_upwards [eventually_ge_atTop 200] with k hk using lower_from hk

end Erdos521.Cone
