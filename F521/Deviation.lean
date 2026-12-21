module
public import F521.Terminal
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

open ProbabilityTheory MeasureTheory Finset
namespace Erdos521
theorem fair_subG : HasSubgaussianMGF sign 1 fairCoin := by
  have hb : ∀ᵐ x ∂fairCoin, sign x ∈ Set.Icc (-1:ℝ) 1 := by
    filter_upwards with x
    cases x <;> norm_num [sign]
  have hc : (∫ x, sign x ∂fairCoin) = 0 := by
    unfold fairCoin
    rw [integral_smul_measure,
      integral_add_measure (integrable_dirac (a := true) (f:=sign) (by simp)) (integrable_dirac (a := false) (f:=sign) (by simp))]
    simp [sign]
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (measurable_of_countable sign).aemeasurable hb hc
  convert h using 1
  ext
  norm_num

theorem sign_subG (i : ℕ) :
    HasSubgaussianMGF (fun ω : Signs => sign (ω i)) 1 rademacherMeasure := by
  refine HasSubgaussianMGF.of_map (X := sign) (measurable_pi_apply i).aemeasurable ?_
  unfold rademacherMeasure
  rw [Measure.infinitePi_map_eval]
  exact fair_subG

theorem partial_deviation {l t : ℕ} (hl : l ≤ t) (m : ℕ) :
    rademacherMeasure.real {ω | 2 * (m:ℝ) + 1 ≤ block ω l} ≤
      Real.exp (-((m:ℝ)^2) / t) := by
  by_cases h : l = 0
  · have e : {ω | 2 * (m:ℝ) + 1 ≤ block ω l} = (∅ : Set Signs) := by
      ext x
      simp only [h, block, range_zero,sum_empty,Set.mem_ofPred_eq,Set.notMem_empty,iff_false]
      linarith [(Nat.cast_nonneg (α:=ℝ) m)]
    rw [e,measureReal_empty]; exact (Real.exp_pos _).le
  have hi := coins_indep.comp (fun _ => sign) (fun _ => measurable_of_countable _)
  have hu := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hi (n:=l) (c:=1)
    (fun i _ => sign_subG i) (by positivity : 0 ≤ 2 * (m:ℝ) + 1)
  refine hu.trans (Real.exp_le_exp.mpr ?_)
  have hl' : (0:ℝ) < l := by positivity
  have ht' := hl'.trans_le (Nat.cast_le.mpr hl)
  simp only [NNReal.coe_one,mul_one]
  rw [neg_div,neg_div,neg_le_neg_iff, div_le_div_iff₀ ht' (by positivity)]
  have hh : (2*(m:ℝ)+1)^2 ≥ 2*(m:ℝ)^2 := by nlinarith [(Nat.cast_nonneg (α:=ℝ) m)]
  calc
    _ = 2*(m:ℝ)^2*l := by ring
    _ ≤ _ := mul_le_mul hh (Nat.cast_le.mpr hl) hl'.le (by positivity)

theorem short_read (t m : ℕ) : Reads (range t) (short t m) := by
  intro ω τ h
  refine exists_congr fun i => ?_
  by_cases hi : i ≤ t
  · have e := block_congr (m:=i) (ω:=ω) (τ:=τ) fun j hj =>
      h _ (mem_range.mpr (hj.trans_le hi))
    rw [e]
  · simp [hi]

theorem short_bound (t m : ℕ) :
    rademacherMeasure.real (short t m) ≤
      ((t:ℝ)+1)*Real.exp (-((m:ℝ)^2) / t) := by
  let J (i : ℕ) := {ω | 2 * (m:ℝ) + 1 ≤ block ω i}
  have e : short t m = ⋃ i ∈ range (t+1), J i := by
    ext x
    simp [short,J]
  rw [e]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have h := sum_le_sum (s:=range (t+1)) (fun i hi => partial_deviation
    (Nat.le_of_lt_succ (mem_range.mp hi)) m)
  simpa [J] using h

theorem cut_lower (k t m : ℕ) :
    (1/16) * rademacherMeasure.real (ends k m) -
      2 * (((t:ℝ)+1)*Real.exp (-((m:ℝ)^2) / t)) ≤
      rademacherMeasure.real (cut k m t) := by
  let A := back (deg k) ⁻¹' anchor (ends k m)
  let B := back (deg k) ⁻¹' short t m
  let C := (back (deg k) ∘ alt) ⁻¹' short t m
  have ea : rademacherMeasure.real A = _ :=
    ((back_law _).measureReal_preimage (anchor_read (read_ends k m)).meas.nullMeasurableSet).trans
      (anchor_mass (read_ends k m))
  have eb : rademacherMeasure.real B ≤ _ :=
    ((back_law _).measureReal_preimage (short_read t m).meas.nullMeasurableSet).trans_le
      (short_bound t m)
  have ec : rademacherMeasure.real C ≤ _ :=
    (((back_law _).comp alt_law).measureReal_preimage (short_read t m).meas.nullMeasurableSet).trans_le
      (short_bound t m)
  have sub : A ⊆ cut k m t ∪ (B ∪ C) := fun x hx => by
    by_cases h : x ∈ B ∪ C
    · exact .inr h
    · exact .inl ⟨hx,h⟩
  have up := (measureReal_mono (μ:=rademacherMeasure) sub).trans (measureReal_union_le _ _)
  linarith [measureReal_union_le (μ:=rademacherMeasure) B C]
end Erdos521
