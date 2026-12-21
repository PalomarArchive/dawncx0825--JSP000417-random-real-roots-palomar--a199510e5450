module
public import F521.FourierEstimate
public import F521.FourierTilt
public import F521.AtomSum

@[expose] public section


open Filter
namespace Erdos521

theorem crossing_bound : ∀ᶠ k : ℕ in atTop,
    rademacherMeasure.real (crossing k) ≤ (29/100 : ℝ) / ((k : ℝ) + 2) :=
  crossing_of_atoms (local_estimate (@tilt))

end Erdos521
