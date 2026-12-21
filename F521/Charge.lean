module
public import F521.Events

@[expose] public section

open MeasureTheory Finset
namespace Erdos521
noncomputable section

def edgeCost (k j : ℕ) :=
  0.16 / (2*(k:ℝ)-1-j) * rademacherMeasure.real (crossing j)

theorem independent_charge {k j m t : ℕ} (hjk : j+2 ≤ 2*k)
    {A : Set Signs} (ha : Reads (range (j+2)) A)
    (hm : rademacherMeasure.real A = rademacherMeasure.real (crossing j)) :
    rademacherMeasure.real (cut k m t ∩ A) ≤ edgeCost k j := by
  let l := (2*k-j-2)/2
  have hle : j+2+2*l ≤ 2*k := by unfold l; omega
  have hu : 2*(k:ℝ)-1-j ≤ 2*((l:ℝ)+1) := by
    have : 2*k ≤ 2*(l+1)+j+1 := by unfold l; omega
    have hc : 2*(k:ℝ) ≤ 2*((l:ℝ)+1)+j+1 := by exact_mod_cast this
    linarith
  have hp : 0 < 2*(k:ℝ)-1-j := by
    have h : (j:ℝ)+2 ≤ 2*k := by exact_mod_cast hjk
    linarith
  apply (broad_indep hle ha).trans
  unfold edgeCost
  rw [hm]
  refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
  apply (mul_le_mul_of_nonneg_left (Cone.upper_all l) (by norm_num : (0:ℝ) ≤ 1/16)).trans
  field_simp
  linarith

theorem charge {k m t : ℕ} (ht : 5 ≤ t) (hu : t ≤ deg k) :
    budget k * (rademacherMeasure.real (cut k m t) - rademacherMeasure.real (good k m t)) ≤
      2 * ∑ j ∈ range (deg k - t), edgeCost k j := by
  classical
  let A := cut k m t
  let B := good k m t
  let I := range (deg k - t)
  let f (j : ℕ) := (A ∩ crossing j).indicator (1 : Signs → ℝ)
  let g (j : ℕ) := (A ∩ alt ⁻¹' crossing j).indicator (1 : Signs → ℝ)
  have hm : MeasurableSet A := cut_meas _ _ _
  have hb : MeasurableSet B := (good_reads hu).meas
  have sub : B ⊆ A := fun _ h => h.1
  have h1 (j) (_ : j ∈ I) : Integrable (f j) rademacherMeasure :=
    (integrable_const (1:ℝ)).indicator (hm.inter (crossing_read j).meas)
  have h2 (j) (_ : j ∈ I) : Integrable (g j) rademacherMeasure :=
    (integrable_const (1:ℝ)).indicator (hm.inter (crossing_read j).alt.meas)
  have h0 : Integrable ((A \ B).indicator (fun _ => budget k)) rademacherMeasure :=
    (integrable_const _).indicator (hm.diff hb)
  have test := integral_mono h0 ((integrable_finsetSum I h1).add (integrable_finsetSum I h2))
    (by
      intro ω
      simp only [Pi.add_apply]
      by_cases h : ω ∈ A
      · have hp : (∑ j ∈ I, f j ω) + (∑ j ∈ I, g j ω) = spent (deg k - t) ω := by
          simp [f,g,spent,I,Set.indicator_apply,h]
        rw [hp]
        by_cases he : ω ∈ B
        · rw [Set.indicator_of_notMem (show ω ∉ A \ B from fun z => z.2 he)]
          unfold spent
          exact add_nonneg (sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
            (sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        · rw [Set.indicator_of_mem (show ω ∈ A \ B from ⟨h,he⟩)]
          exact le_of_not_gt (fun lt => he ⟨h,lt⟩)
      · simp [h,f,g])
  simp only [Pi.add_apply] at test
  rw [integral_indicator_const _ (hm.diff hb),measureReal_sdiff sub hb,smul_eq_mul,mul_comm,
    integral_add (integrable_finsetSum I h1) (integrable_finsetSum I h2),
    integral_finsetSum I h1,integral_finsetSum I h2] at test
  refine test.trans ?_
  rw [two_mul]
  apply add_le_add
  · refine sum_le_sum fun j hj => ?_
    unfold f
    rw [integral_indicator_one (hm.inter (crossing_read j).meas)]
    have h := mem_range.mp hj
    exact independent_charge (by unfold deg at h; omega) (crossing_read j) rfl
  · refine sum_le_sum fun j hj => ?_
    unfold g
    rw [integral_indicator_one (hm.inter (crossing_read j).alt.meas)]
    have h := mem_range.mp hj
    exact independent_charge (by unfold deg at h; omega) (crossing_read j).alt
      (alt_law.measureReal_preimage (crossing_read j).meas.nullMeasurableSet)
end
end Erdos521
