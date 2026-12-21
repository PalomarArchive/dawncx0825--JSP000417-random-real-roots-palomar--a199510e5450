module
public import F521.FourierArea
public import F521.FourierInvert

@[expose] public section

open Real MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace Erdos521
set_option maxHeartbeats 600000

lemma vanishing_area :
    ∀ᶠ k : ℕ in atTop, exp (-((k:ℝ)+2)/30000000) ≤ 0.01/((k:ℝ)+2)^2 := by
  have h : Tendsto (fun k : ℕ => ((k:ℝ)+2)/30000000) atTop atTop :=
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).atTop_div_const
      (by norm_num)
  have g := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h
  filter_upwards [g.eventually (ge_mem_nhds (show (0:ℝ) < 0.01/30000000^2 by norm_num))] with k hk
  simp only [Function.comp_apply,←neg_div] at hk
  rw [le_div_iff₀ (by positivity : 0 < ((k:ℝ)+2)^2)]
  linarith only [hk]

lemma integral_to_atom {x p a b t : ℝ} (ht : 0 < t)
    (h1 : π^2*exp b*p ≤ x)
    (h2 : x ≤ exp a * (√(π/(0.495*t)) * √(π/(0.041*t^3)) + π^2*exp (-t/30000000)))
    (h3 : exp (-t/30000000) ≤ 0.01/t^2) :
    p ≤ exp (a-b) * (2.25/t^2) := by
  have hc : √(π/(0.495*t)) * √(π/(0.041*t^3)) + π^2*exp (-t/30000000)
      ≤ π^2*(2.25/t^2) := by
    have d := add_le_add (radical_bound ht) (mul_le_mul_of_nonneg_left h3 (sq_nonneg π))
    apply d.trans
    exact le_of_eq (by ring)
  apply le_of_mul_le_mul_left _ (show 0 < π^2*exp b by positivity)
  apply (h1.trans h2).trans
  apply (mul_le_mul_of_nonneg_left hc (exp_pos a).le).trans
  exact le_of_eq (by rw [exp_sub]; field_simp)

lemma tilt_finish {t s d : ℝ} (ht : 100 ≤ t)
    (h : d ≤ -2*s^2/t + 0.001 ∨ d ≤ -t/1000000) :
    exp d * (2.25/t^2) ≤ 2.26/t^2 * exp (-2*s^2/t) + exp (-t/1000000) := by
  have ht' : 0 < t := by linarith
  rcases h with h|h
  · apply le_add_of_le_of_nonneg _ (exp_pos _).le
    have e : exp 0.001 ≤ 1.002 :=
      (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    apply (mul_le_mul_of_nonneg_right (exp_le_exp.mpr h) (show 0 ≤ 2.25/t^2 by positivity)).trans
    rw [exp_add]
    have hh : exp 0.001 * 2.25 ≤ 2.26 := by linarith
    apply le_trans (b:=2.26*(exp (-2*s^2/t)/t^2))
    · convert mul_le_mul_of_nonneg_right hh
        (show 0 ≤ exp (-2*s^2/t)/t^2 by positivity) using 1
      ring
    · exact le_of_eq (by ring)
  · apply le_add_of_nonneg_of_le (by positivity)
    have hr : 2.25/t^2 ≤ 1 := by rw [div_le_iff₀ (by positivity : 0 < t^2)]; nlinarith
    exact (mul_le_of_le_one_right (exp_pos d).le hr).trans (exp_le_exp.mpr h)

def TiltBound : Prop := ∀ {m : ℕ}, 100 ≤ (m:ℝ) → ∀ w s : ℝ, w*s ≤ 0 →
    ∃ u v : ℝ, (∀ j ∈ range m, |u*(j:ℝ)+v| ≤ 0.01) ∧
      (logSize m u v - (u*w+v*s) ≤ -2*s^2/(m:ℝ) + 0.001 ∨
       logSize m u v - (u*w+v*s) ≤ -(m:ℝ)/1000000)

theorem local_estimate (ready : TiltBound) :
    ∀ᶠ k : ℕ in atTop, ∀ w s : ℝ, w*s ≤ 0 →
      rademacherMeasure.real {ω | W ω k = w ∧ S ω k = s} ≤
        2.26 / ((k:ℝ)+2)^2 * exp (-2*s^2/((k:ℝ)+2)) + exp (-((k:ℝ)+2)/1000000) := by
  filter_upwards [vanishing_area,eventually_ge_atTop 100] with k he hk
  intro w s hs
  have hm : 100 ≤ ((k+2:ℕ):ℝ) := by exact_mod_cast (show 100 ≤ k+2 by omega)
  obtain ⟨u,v,hu,hv⟩ := ready hm w s hs
  have a := invert_bound k w s u v
  have b := area hm hu
  push_cast at b hv hm
  have c := integral_to_atom (by positivity : (0:ℝ) < k+2) a b he
  exact c.trans (tilt_finish hm hv)
end Erdos521
