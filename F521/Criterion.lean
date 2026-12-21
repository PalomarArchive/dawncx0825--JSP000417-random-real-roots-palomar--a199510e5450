module
public import F521.Endpoint
public import F521.Burst

@[expose] public section

open MeasureTheory Filter Finset
open scoped Topology
namespace Erdos521

/-- Good events indexed by the number of sign pairs. -/
structure Family (G : ℕ → Set Signs) (a : ℝ) : Prop where
  measurable : ∀ i, MeasurableSet (G i)
  positive : 0 < a
  lower : ∀ᶠ (i : ℕ) in atTop, a / ((i:ℝ)+1) ≤ rademacherMeasure.real (G i)
  pairs : ∀ᶠ i in atTop, ∀ j ≥ i, rademacherMeasure.real (G i ∩ G j) ≤
    4 / (((i:ℝ)+1)*((↑(j-i):ℝ)+1))
  few : ∀ᶠ i in atTop, ∀ ω ∈ G i, Sparse ω (2*i+3)

theorem Family.mass {G : ℕ → Set Signs} {a : ℝ}
    (f : Family G a) : a^2 ≤ 8 * rademacherMeasure.real recurrent := by
  let w : ℕ → ℝ := fun i => 2 * (1 / ((i:ℝ)+1))
  have hw : ∀ i, 0 ≤ w i := by intro i; unfold w; positivity
  have hd : Tendsto (fun n => ∑ i ∈ range n, w i) atTop atTop := by
    simp only [w, ← mul_sum]
    exact Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (by norm_num)
  have ha := f.positive
  have lower : ∀ᶠ (i : ℕ) in atTop, a/2 * w i ≤ rademacherMeasure.real (G i) := by
    filter_upwards [f.lower] with i hi
    convert hi using 1
    unfold w
    ring
  have upper : ∀ᶠ i in atTop, ∀ j ≥ i,
      rademacherMeasure.real (G i ∩ G j) ≤ w i * w (j-i) := by
    filter_upwards [f.pairs] with i hi j hij
    refine (hi j hij).trans_eq ?_
    unfold w
    field_simp; ring
  have sub : {x | ∃ᶠ i in atTop, x ∈ G i} ⊆ recurrent := by
    intro ω hω
    rw [recurrent, Set.mem_ofPred, frequently_atTop]
    intro n
    obtain ⟨i,hg,hi,hs⟩ :=
      ((show ∃ᶠ i in atTop, ω ∈ G i from hω).and_eventually
        ((eventually_ge_atTop (n+1)).and f.few)).exists
    exact ⟨2*i+3, by omega, ⟨i+1, by omega⟩, hs ω hg⟩
  have h := Burst.repeated f.measurable hw hd (by positivity) lower upper
  have hm := measureReal_mono (μ := rademacherMeasure) sub
  linarith

theorem Family.disproof {G : ℕ → Set Signs} {a : ℝ} (f : Family G a) :
    ¬ Claim ∧ ¬ ∀ᵐ ω ∂rademacherMeasure,
      Tendsto (fun n : ℕ => ((littlewoodPolynomial ω n).roots.card : ℝ) / Real.log n)
        atTop (𝓝 (2 / Real.pi)) := by
  apply both
  have ha := f.positive
  have h := f.mass
  exact ENNReal.toReal_pos_iff.mp (show 0 < (rademacherMeasure recurrent).toReal by
    rw [← measureReal_def]
    nlinarith) |>.1
end Erdos521
