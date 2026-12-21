module
public import F521.FourierNorm

@[expose] public section

open Finset
noncomputable section
namespace Erdos521

lemma tilt_aux {m : ℕ} (hm : 100 ≤ (m:ℝ)) (w s z : ℝ)
    (hz : |z| ≤ 0.001*m) (hw : w*z ≤ 0) (hs : z^2 ≤ z*s) :
    ∃ u v : ℝ, (∀ j ∈ range m, |u*(j:ℝ)+v| ≤ 0.01) ∧
      logSize m u v - (u*w+v*s) ≤ -2*z^2/(m:ℝ) + 0.00001 := by
  have hp : (0:ℝ) < m := by linarith
  let u := -6*z/(m:ℝ)^2
  let v := 4*z/(m:ℝ)
  refine ⟨u,v,?_,?_⟩
  · intro j hj
    have hj' : (j:ℝ) ≤ m := by exact_mod_cast (mem_range.mp hj).le
    apply (abs_add_le _ _).trans
    unfold u v
    rw [abs_mul,abs_div,abs_mul,abs_div,abs_mul,abs_neg,
      abs_of_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j), abs_of_pos hp, abs_of_nonneg (sq_nonneg (m:ℝ))]
    norm_num
    calc
      _ ≤ (6*(0.001*m)/(m:ℝ)^2)*m + 4*(0.001*m)/m := by gcongr
      _ ≤ _ := by field_simp; linarith
  · have he : logSize m u v = 2*z^2/(m:ℝ)+3*z^2/(m:ℝ)^2+3*z^2/(m:ℝ)^3 := by
      unfold logSize u v
      rw [← sum_div, quadratic]
      field_simp
      ring
    have hx : z^2 ≤ (0.001*m)^2 := by rw [← sq_abs]; gcongr
    have h2 : 3*z^2/(m:ℝ)^2 ≤ 0.000003 := by field_simp; linarith
    have h3 : 3*z^2/(m:ℝ)^3 ≤ 3*z^2/(m:ℝ)^2 := by
      gcongr
      linarith
      norm_num
    have h4 : 0 ≤ u*w := by
      unfold u
      field_simp
      linarith
    have h5 : 4*z^2/(m:ℝ) ≤ v*s := by
      unfold v
      field_simp
      linarith
    rw [he]
    simp only [div_eq_mul_inv] at h2 h3 h5 ⊢
    linarith

theorem tilt {m : ℕ} (hm : 100 ≤ (m:ℝ)) (w s : ℝ) (hws : w*s ≤ 0) :
    ∃ u v : ℝ, (∀ j ∈ Finset.range m, |u*(j:ℝ)+v| ≤ 0.01) ∧
      (logSize m u v - (u*w+v*s) ≤ -2*s^2/(m:ℝ) + 0.001 ∨
       logSize m u v - (u*w+v*s) ≤ -(m:ℝ)/1000000) := by
  have hp : (0:ℝ) < m := by linarith
  by_cases hs : |s| ≤ 0.001*m
  · obtain ⟨u,v,h₁,h₂⟩ := tilt_aux hm w s s hs hws (by rw [sq])
    exact ⟨u,v,h₁,Or.inl (by linarith)⟩
  obtain ⟨z,hz,hw,he⟩ : ∃ z : ℝ, |z| = 0.001*m ∧ w*z ≤ 0 ∧ z^2 ≤ z*s := by
    rcases le_or_gt 0 s with h|h
    · rw [abs_of_nonneg h] at hs
      have hw : w ≤ 0 := nonpos_of_mul_nonpos_left hws (by linarith)
      refine ⟨0.001*m,abs_of_pos (by positivity),mul_nonpos_of_nonpos_of_nonneg hw
        (by positivity),?_⟩
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · rw [abs_of_neg h] at hs
      have hw : 0 ≤ w := nonneg_of_mul_nonpos_left hws h
      refine ⟨-(0.001*m),by rw [abs_neg,abs_of_pos (by positivity)],
        mul_nonpos_of_nonneg_of_nonpos hw (by linarith),?_⟩
      rw [sq]
      exact mul_le_mul_of_nonpos_left (by linarith) (by linarith)
  obtain ⟨u,v,h₁,h₂⟩ := tilt_aux hm w s z hz.le hw he
  refine ⟨u,v,h₁,Or.inr (h₂.trans ?_)⟩
  rw [← sq_abs,hz]
  field_simp
  nlinarith
end Erdos521
