module
public import F521.Cross
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section


open MeasureTheory Finset Real
noncomputable section
namespace Erdos521

def osc (r a : ℝ) : ℂ :=
  (Complex.exp (r + a * Complex.I) + Complex.exp (-(r + a * Complex.I))) / 2

def torus (m : ℕ) (u v x y : ℝ) :=
  ∏ j ∈ range m, ‖osc (u*j+v) (x*j+y)‖

def kernelVolume (m : ℕ) (u v : ℝ) :=
  ∫ x in -(π/2)..π/2, ∫ y in -(π/2)..π/2, torus m u v x y

def InversionBound : Prop := ∀ (k : ℕ) (w s u v : ℝ),
  π^2 * Real.exp (u*w+v*s) *
    rademacherMeasure.real {ω | W ω k = w ∧ S ω k = s} ≤ kernelVolume (k+2) u v

end Erdos521
