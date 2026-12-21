module
public import F521.LogCost

@[expose] public section

open Finset Filter MeasureTheory
namespace Erdos521

def trial (k : ℕ) := good k (m k) (t k)

theorem trial_lower (h : LocalBound) : ∀ᶠ (k : ℕ) in atTop,
    (0.0003:ℝ) / ((k:ℝ)+1) ≤ rademacherMeasure.real (trial k) := by
  filter_upwards [sum_charge h,lim_scale,Cone.lower,t_grows.eventually (eventually_ge_atTop 5)]
    with k hc hs hl ht
  have hlo : 1.26 / ((k:ℝ)+1) ≤ rademacherMeasure.real (ends k (m k)) :=
    hl _ hs.1
  have hp : (0:ℝ) < k+1 := by positivity
  have hcut : 0.07865 / ((k:ℝ)+1) ≤ rademacherMeasure.real (cut k (m k) (t k)) := by
    apply le_trans _ (cut_lower k (t k) (m k))
    have e : 0.07865 / ((k:ℝ)+1) = 1/16 * (1.26 / ((k:ℝ)+1)) - 0.0001/((k:ℝ)+1) := by ring
    linarith [hs.2.2.1]
  have hstep := charge (k:=k) (m:=m k) ht hs.2.1
  have ht' := mul_le_mul_of_nonneg_left hstep hp.le
  have hlog : 0 < Real.log (deg k) := Real.log_pos (by
    exact_mod_cast (show 1 < deg k by unfold deg; omega))
  rw [div_le_iff₀ hp] at hcut ⊢
  unfold trial
  unfold budget at ht'
  apply le_of_mul_le_mul_left _ hlog
  linarith [mul_le_mul_of_nonneg_left hcut hlog.le]

theorem trial_family (h : LocalBound) : Family trial 0.0003 where
  measurable i := (good_reads (scale_floor i).2).meas
  positive := by norm_num
  lower := trial_lower h
  pairs := Eventually.of_forall fun i _j hij => good_pairs (scale_floor i).2 hij
  few := Eventually.of_forall fun i => good_few (scale_floor i).2

theorem recurrent_measurable : MeasurableSet recurrent := by
  let A (n : ℕ) := {ω | Odd n ∧ Sparse ω n}
  have h (n : ℕ) : MeasurableSet (A n) := by
    apply measurable_prefix (n+1)
    intro ω τ he
    have e : littlewoodPolynomial ω n = littlewoodPolynomial τ n :=
      sum_congr rfl fun i hi => by rw [he i (mem_range.mp hi)]
    simp only [A,Set.mem_ofPred_eq,Sparse,total,e]
  have eq : recurrent = ⋂ i, ⋃ j ≥ i, A j := by
    ext ω
    simp only [recurrent,Set.mem_ofPred_eq,frequently_atTop,Set.mem_iInter,
      Set.mem_iUnion,exists_prop,A]
  rw [eq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => h j

theorem recurrence_lower (h : LocalBound) :
    9 / (800000000 : ℝ) ≤ rademacherMeasure.real recurrent := by
  linarith [(trial_family h).mass]

end Erdos521
