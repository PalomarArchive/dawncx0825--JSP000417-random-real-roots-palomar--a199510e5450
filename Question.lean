module
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/- Type comparison only. Derived from the Formal Conjectures Authors'
   Erdős problem 521 under Apache-2.0. SHA-256 of the input statement file
   581be0ab8223f1472b89e3fb3b1ada077201c0d5ca897296cdbf78eb012df212 -/
namespace StatementReview
open Filter
open scoped Topology
open MeasureTheory Polynomial
def sign (b : Bool) : ℝ := if b then 1 else -1

noncomputable def fairCoin : Measure Bool :=
  (2 : ENNReal)⁻¹ • (Measure.dirac true + Measure.dirac false)

noncomputable def rademacherMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ fairCoin)

noncomputable def littlewoodPolynomial (ω : ℕ → Bool) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (sign (ω k))

noncomputable def realRootCount (ω : ℕ → Bool) (n : ℕ) : ℕ :=
  Set.ncard ((littlewoodPolynomial ω n).rootSet ℝ)

def Claim : Prop :=
  ∀ᵐ ω ∂rademacherMeasure,
    Tendsto (fun n : ℕ ↦ (realRootCount ω n : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 ((2 : ℝ) / Real.pi))


/-- Erdős 521. For the truncations of an infinite sequence of independent fair signs, the distinct real root count divided by log n need not converge almost surely to 2/π. -/
theorem solve521 : ¬ Claim :=
  by sorry
end StatementReview
