module
public import Challenge
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

open MeasureTheory Polynomial Filter
open scoped Topology
namespace Erdos521
abbrev Signs := ℕ → Bool

instance : IsProbabilityMeasure fairCoin := by
  constructor
  simp [fairCoin, ← two_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by simp)

instance : IsProbabilityMeasure rademacherMeasure := by
  unfold rademacherMeasure
  infer_instance

noncomputable def total (ω : Signs) (n : ℕ) := (littlewoodPolynomial ω n).roots.card

theorem distinct_le_total (ω : Signs) (n : ℕ) : realRootCount ω n ≤ total ω n := by
  unfold realRootCount total
  rw [Polynomial.rootSet, Set.ncard_coe_finset]
  simpa [Polynomial.aroots] using (littlewoodPolynomial ω n).roots.toFinset_card_le

def Sparse (ω : Signs) (n : ℕ) : Prop :=
  (total ω n : ℝ) < (63 / 100 : ℝ) * Real.log n + 2

theorem eventually_dense {r : ℕ → ℕ} {ω : Signs}
    (hr : ∀ n, r n ≤ total ω n)
    (h : Tendsto (fun n : ℕ => (r n : ℝ) / Real.log n) atTop (𝓝 (2 / Real.pi))) :
    ∀ᶠ n in atTop, ¬ Sparse ω n := by
  have bound : (631 / 1000 : ℝ) < 2 / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_d2]
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (lt_mem_nhds bound), ht.eventually (eventually_ge_atTop 2000)]
    with n hn hlog
  change 2000 ≤ Real.log (n : ℝ) at hlog
  change 631 / 1000 < (r n : ℝ) / Real.log n at hn
  rw [lt_div_iff₀ (show 0 < Real.log (n : ℝ) by linarith)] at hn
  have ht' : (r n : ℝ) ≤ total ω n := by exact_mod_cast hr n
  unfold Sparse
  linarith

def recurrent : Set Signs := {ω | ∃ᶠ n in atTop, Odd n ∧ Sparse ω n}

theorem exclude {R : Signs → ℕ → ℕ}
    (hR : ∀ ω n, R ω n ≤ total ω n)
    (hrec : 0 < rademacherMeasure recurrent) :
    ¬ ∀ᵐ ω ∂rademacherMeasure,
      Tendsto (fun n : ℕ => (R ω n : ℝ) / Real.log n) atTop (𝓝 (2 / Real.pi)) := by
  intro hc
  apply hrec.ne'
  refine measure_mono_null ?_ (ae_iff.mp hc)
  intro ω hω h
  exact hω ((eventually_dense (hR ω) h).mono (fun _ he ho => he ho.2))

theorem both (hrec : 0 < rademacherMeasure recurrent) :
    ¬ Claim ∧ ¬ ∀ᵐ ω ∂rademacherMeasure,
      Tendsto (fun n : ℕ => ((littlewoodPolynomial ω n).roots.card : ℝ) / Real.log n)
        atTop (𝓝 (2 / Real.pi)) :=
  ⟨exclude distinct_le_total hrec, exclude (R := total) (fun _ _ => le_rfl) hrec⟩
end Erdos521
