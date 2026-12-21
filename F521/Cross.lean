module
public import F521.Endpoint

@[expose] public section

open Finset
namespace Erdos521
noncomputable section
def W (ω : Signs) (k : ℕ) := ∑ i ∈ range (k+2), (((k+1-i : ℕ) : ℝ) * sign (ω i))
def S (ω : Signs) (k : ℕ) := ∑ i ∈ range (k+2), sign (ω i)
def crossing (k : ℕ) := {ω : Signs |
  (W ω k ≤ 0 ∧ 0 < W ω k + S ω k) ∨ (0 ≤ W ω k ∧ W ω k + S ω k < 0)}
end
end Erdos521
