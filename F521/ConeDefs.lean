module
public import F521.Endpoint

@[expose] public section


open MeasureTheory Finset
noncomputable section
namespace Erdos521.Cone

def u (ω : Signs) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, (sign (ω (2*j)) + sign (ω (2*j+1))) / 2

def v (ω : Signs) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, (sign (ω (2*j)) - sign (ω (2*j+1))) / 2

def path (k : ℕ) : Set Signs := {ω | ∀ i ≤ k, 0 ≤ u ω i ∧ 0 ≤ v ω i}

def bad (k m : ℕ) : Set Signs := {ω ∈ path k | u ω k < m ∨ v ω k < m}

end Erdos521.Cone
