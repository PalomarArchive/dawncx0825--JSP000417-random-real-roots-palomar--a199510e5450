module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.PSeries

@[expose] public section


/-! A one-sided convolution criterion for repeated visits to a family of events.
The kernel need only have divergent mass. No mutual independence is required. -/
open MeasureTheory Filter Finset
open scoped Topology
namespace Burst
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {E : ℕ → Set Ω}

theorem test (hm : ∀ i, MeasurableSet (E i)) (I : Finset ℕ)
    {U : Set Ω} (hu : MeasurableSet U) (sub : ∀ i ∈ I, E i ⊆ U) (t : ℝ) :
    2 * t * (∑ i ∈ I, μ.real (E i)) ≤
    (∑ i ∈ I, ∑ j ∈ I, μ.real (E i ∩ E j)) + t^2 * μ.real U := by
  classical
  let X : Ω → ℝ := fun x => ∑ i ∈ I, (E i).indicator 1 x
  let Y : Ω → ℝ := fun x => ∑ i ∈ I, ∑ j ∈ I, (E i ∩ E j).indicator 1 x
  have hi {S : Set Ω} (hs : MeasurableSet S) : Integrable (S.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have hx : Integrable X μ := integrable_finsetSum I fun i _ => hi (hm i)
  have hy : Integrable Y μ := integrable_finsetSum I fun i _ =>
    integrable_finsetSum I fun j _ => hi ((hm i).inter (hm j))
  have xy (x : Ω) : X x ^ 2 = Y x := by
    unfold X Y
    rw [sq, Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : x ∈ E i <;> simp [Set.indicator_apply, h]
  have h := integral_mono (hx.const_mul (2*t)) (hy.add ((hi hu).const_mul (t^2)))
    (by
      intro x
      change 2*t*X x ≤ Y x + t^2*U.indicator 1 x
      rw [← xy]
      by_cases h : x ∈ U
      · simp only [Set.indicator_of_mem h, Pi.one_apply]
        nlinarith [sq_nonneg (X x - t)]
      · have hx0 : X x = 0 := sum_eq_zero fun i hI =>
          Set.indicator_of_notMem (fun he => h (sub i hI he)) _
        simp [hx0, h])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hy ((hi hu).const_mul (t^2)),
    integral_const_mul, integral_indicator_one hu] at h
  have hx' : (∫ x, X x ∂μ) = ∑ i ∈ I, μ.real (E i) := by
    unfold X
    rw [integral_finsetSum I (fun i _ => hi (hm i))]
    exact sum_congr rfl fun i _ => integral_indicator_one (hm i)
  have hy' : (∫ x, Y x ∂μ) = ∑ i ∈ I, ∑ j ∈ I, μ.real (E i ∩ E j) := by
    unfold Y
    rw [integral_finsetSum I (fun i _ =>
      integrable_finsetSum I fun j _ => hi ((hm i).inter (hm j)))]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum I (fun j _ => hi ((hm i).inter (hm j)))]
    exact sum_congr rfl fun j _ => integral_indicator_one ((hm i).inter (hm j))
  rwa [hx', hy'] at h

variable {w : ℕ → ℝ}
omit [IsFiniteMeasure μ] in
theorem convolution (hw : ∀ i, 0 ≤ w i) (N M : ℕ)
    (bound : ∀ i j, N ≤ i → i ≤ j → μ.real (E i ∩ E j) ≤ w i * w (j-i)) :
    (∑ i ∈ Ico N M, ∑ j ∈ Ico N M, μ.real (E i ∩ E j)) ≤
    2 * (∑ i ∈ range M, w i)^2 := by
  let f (i j : ℕ) := if i ≤ j then w i * w (j-i) else 0
  let S := Ico N M
  have a : (∑ i ∈ S, ∑ j ∈ S, f i j) ≤ (∑ i ∈ range M, w i)^2 := by
    rw [sq, sum_mul]
    have hs : S ⊆ range M := fun j hj => mem_range.mpr (mem_Ico.mp hj).2
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
      (fun i _ _ => mul_nonneg (hw i) (sum_nonneg (fun k _ => hw k))))
    refine sum_le_sum fun i hi => ?_
    have hFi : S.filter (fun j => i ≤ j) = Ico i M := by
      have := (mem_Ico.mp hi).1
      ext j
      simp [S]
      omega
    unfold f
    rw [← sum_filter, hFi, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left, ← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) (fun k _ _ => hw k)) (hw i)
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (f i j + f j i) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      have fn (r s : ℕ) : 0 ≤ f r s := by
        unfold f
        split
        · exact mul_nonneg (hw _) (hw _)
        · exact le_rfl
      rcases le_total i j with h | h
      · refine le_add_of_le_of_nonneg ?_ (fn _ _)
        simpa only [f, h, ↓reduceIte] using bound i j (mem_Ico.mp hi).1 h
      · rw [Set.inter_comm]
        refine le_add_of_nonneg_of_le (fn _ _) ?_
        simpa only [f, h, ↓reduceIte] using bound j i (mem_Ico.mp hj).1 h
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun i j => f j i), two_mul]
      exact add_le_add a a

theorem repeated (hm : ∀ i, MeasurableSet (E i)) (hw : ∀ i, 0 ≤ w i)
    (hd : Tendsto (fun n => ∑ i ∈ range n, w i) atTop atTop)
    {a : ℝ} (ha : 0 < a)
    (lower : ∀ᶠ i in atTop, a * w i ≤ μ.real (E i))
    (upper : ∀ᶠ i in atTop, ∀ j ≥ i, μ.real (E i ∩ E j) ≤ w i * w (j-i)) :
    a^2 ≤ 2 * μ.real {x | ∃ᶠ i in atTop, x ∈ E i} := by
  let U (n : ℕ) := ⋃ i ≥ n, E i
  have hu (n : ℕ) : MeasurableSet (U n) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hm i
  have hanti : Antitone U := by
    intro i j hij x hx
    obtain ⟨k,hjk,hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨k, hij.trans hjk, hx⟩
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun i => (hu i).nullMeasurableSet) hanti ⟨0,measure_ne_top _ _⟩
  have tt : Tendsto (fun i => 2 * μ.real (U i)) atTop (𝓝 (2 * μ.real (⋂ i, U i))) :=
    ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht).const_mul 2
  have eq : {x | ∃ᶠ i in atTop, x ∈ E i} = ⋂ i, U i := by
    ext x
    simp only [Set.mem_ofPred_eq, frequently_atTop, Set.mem_iInter, U, Set.mem_iUnion, exists_prop]
  rw [eq]
  apply ge_of_tendsto tt
  obtain ⟨k,hk⟩ := eventually_atTop.1 (lower.and upper)
  filter_upwards [eventually_ge_atTop k] with n hn
  let H (m : ℕ) := ∑ i ∈ range m, w i
  change Tendsto H atTop atTop at hd
  by_contra! hbad
  have hp : 0 < a^2 - 2 * μ.real (U n) := by linarith
  obtain ⟨m, hm1, hm2, hm3⟩ :=
    ((hd.eventually (eventually_gt_atTop (2*a^2*H n / (a^2 - 2 * μ.real (U n))))).and
     ((hd.eventually (eventually_gt_atTop 0)).and (eventually_ge_atTop n))).exists
  rw [div_lt_iff₀ hp] at hm1
  have hfirst : a * (H m - H n) ≤ ∑ i ∈ Ico n m, μ.real (E i) := by
    unfold H
    rw [← sum_Ico_eq_sub w hm3, mul_sum]
    exact sum_le_sum fun i hi => (hk i (hn.trans (mem_Ico.mp hi).1)).1
  have hsecond := convolution (μ := μ) (E := E) hw n m
    (fun i j hni hij => (hk i (hn.trans hni)).2 j hij)
  have htest := test (μ := μ) hm (Ico n m) (hu n)
    (fun i hi x hx => Set.mem_iUnion₂.mpr ⟨i,(mem_Ico.mp hi).1,hx⟩) (2 * H m / a)
  have hh : 2 * (2 * H m / a) * (a * (H m - H n)) ≤
      2 * H m ^ 2 + (2 * H m / a)^2 * μ.real (U n) :=
    (mul_le_mul_of_nonneg_left hfirst (by positivity)).trans
      (htest.trans (add_le_add_left hsecond _))
  field_simp at hh
  nlinarith [mul_lt_mul_of_pos_left hm1 hm2]
end Burst
