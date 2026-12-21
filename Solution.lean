module
public import F521.Assembly
public import F521.Fourier

@[expose] public section


open MeasureTheory Filter
open scoped Topology

namespace Erdos521

theorem rare_odd_degrees :
    MeasurableSet recurrent ∧ 9 / (800000000 : ℝ) ≤ rademacherMeasure.real recurrent :=
  ⟨recurrent_measurable, recurrence_lower crossing_bound⟩

theorem erdos_521 : ¬ Claim :=
  (trial_family crossing_bound).disproof.1

theorem erdos_521_with_multiplicity :
    ¬ ∀ᵐ ω ∂rademacherMeasure,
      Tendsto (fun n : ℕ ↦ ((littlewoodPolynomial ω n).roots.card : ℝ) / Real.log (n : ℝ))
        atTop (𝓝 ((2 : ℝ) / Real.pi)) :=
  (trial_family crossing_bound).disproof.2

end Erdos521
