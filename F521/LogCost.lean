module
public import F521.Charge
public import F521.Scale

@[expose] public section


open Finset Filter MeasureTheory Real
namespace Erdos521
noncomputable section

def potential (k j : ℕ) := Real.log ((j:ℝ)+1) - Real.log (2*(k:ℝ)-1-j)
def LocalBound : Prop := ∀ᶠ k : ℕ in atTop, rademacherMeasure.real (crossing k) ≤
    (29/100 : ℝ) / ((k : ℝ) + 2)

theorem log_step {x : ℝ} (hx : 1 < x) : 1/x ≤ log x - log (x-1) := by
  have h := log_le_sub_one_of_pos (show 0 < (x-1)/x from
    div_pos (by linarith) (by linarith))
  rw [log_div (by linarith) (by linarith)] at h
  have e : (x-1)/x = 1-1/x := by rw [sub_div,div_self (by linarith : x ≠ 0)]
  linarith

theorem potential_step {k j : ℕ} (h : j+3 ≤ 2*k) :
    1 / ((j:ℝ)+2) + 1 / (2*(k:ℝ)-1-j) ≤ potential k (j+1) - potential k j := by
  have h' : (j:ℝ)+3 ≤ 2*k := by exact_mod_cast h
  have a := log_step (x:=(j:ℝ)+2) (by linarith [(Nat.cast_nonneg (α:=ℝ) j)])
  have b := log_step (x:=2*(k:ℝ)-1-j) (by linarith)
  unfold potential
  push_cast
  rw [show (j:ℝ)+2-1 = j+1 by ring] at a
  rw [show 2*(k:ℝ)-1-j-1 = 2*k-1-(j+1) by ring] at b
  rw [show (j:ℝ)+1+1 = j+2 by ring]
  linarith

theorem scaled_charge {J k j : ℕ} (hk : 100 ≤ k) (hJ : J+1 ≤ k)
    (hj : j+3 ≤ 2*k)
    (hb : ∀ j ≥ J, rademacherMeasure.real (crossing j) ≤ (29/100 : ℝ) / ((j:ℝ)+2)) :
    2*((k:ℝ)+1)*edgeCost k j ≤ (if j < J then (1:ℝ) else 0) +
      0.0468 * (potential k (j+1) - potential k j) := by
  have hstep := potential_step hj
  have h' : (j:ℝ)+3 ≤ 2*k := by exact_mod_cast hj
  have hpos : 0 < 2*(k:ℝ)-1-j := by linarith
  have hkp : (100:ℝ) ≤ k := by exact_mod_cast hk
  unfold edgeCost
  split
  · rename_i small
    have he : (j:ℝ)+2 ≤ k := by exact_mod_cast (show j+2 ≤ k by omega)
    have hn : 0 ≤ potential k (j+1) - potential k j := le_trans (by positivity) hstep
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by norm_num) hn)
    calc
      _ ≤ 2*((k:ℝ)+1)*(0.16/(2*(k:ℝ)-1-j)*1) := by
        gcongr
        exact measureReal_le_one
      _ ≤ 1 := by field_simp; linarith
  · rename_i large
    rw [zero_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left hstep (by norm_num : (0:ℝ) ≤ 0.0468))
    calc
      _ ≤ 2*((k:ℝ)+1)*(0.16/(2*(k:ℝ)-1-j)*(29/100/((j:ℝ)+2))) := by
        gcongr
        exact hb _ (by omega)
      _ ≤ _ := by field_simp; linarith

theorem potential_telescope (k : ℕ) (hk : 100 ≤ k) (ht : 8 ≤ t k)
    (hu : t k ≤ deg k)
    (hl : (19/20 : ℝ)*log (deg k) - 1 ≤ log ((t k:ℝ) - 3)) :
    (∑ i ∈ range (deg k - t k), (potential k (i+1) - potential k i)) ≤
      1.05 * log (deg k) + 2 := by
  rw [sum_range_sub]
  have he : (8:ℝ) ≤ t k := by exact_mod_cast ht
  have hkp : (100:ℝ) ≤ k := by exact_mod_cast hk
  have hdeg : (deg k:ℝ) = 2*k+3 := by unfold deg; push_cast; rfl
  have ha := log_le_sub_one_of_pos (show 0 < ((t k:ℝ)-3)/((t k:ℝ)-4) from
    div_pos (by linarith) (by linarith))
  rw [log_div (by linarith) (by linarith)] at ha
  have hb : ((t k:ℝ)-3)/((t k:ℝ)-4) ≤ 2 := by
    rw [div_le_iff₀ (by linarith : 0 < (t k:ℝ)-4)]
    linarith
  have hc : log ((deg k:ℝ) - t k + 1) ≤ log (deg k) := by
    apply Real.log_le_log
    · linarith [(show (t k:ℝ) ≤ deg k by exact_mod_cast hu)]
    · linarith
  have hd : log (2*(k:ℝ)-1) ≤ log (deg k) :=
    Real.log_le_log (by linarith) (by linarith)
  unfold potential
  rw [Nat.cast_sub hu,Nat.cast_zero,zero_add,log_one,sub_zero,
    show 2*(k:ℝ)-1-((deg k:ℝ)-t k) = (t k:ℝ)-4 by linarith]
  linarith

theorem sum_charge (h : LocalBound) :
    ∀ᶠ (k : ℕ) in atTop, 2*((k:ℝ)+1)*(∑ j ∈ range (deg k - t k), edgeCost k j)
      ≤ 0.0493 * log (deg k) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp h
  have ht := Real.tendsto_log_atTop.comp degree_large
  filter_upwards [eventually_ge_atTop 100, eventually_ge_atTop (J+1), lim_scale,
    t_grows.eventually (eventually_ge_atTop 8),
    ht.eventually (eventually_ge_atTop (10000*((J:ℝ)+1)))] with k hk hkj hs hu hl
  change 10000*((J:ℝ)+1) ≤ log (deg k) at hl
  rw [Finset.mul_sum]
  refine (sum_le_sum (fun i hi => scaled_charge hk hkj (j:=i)
    (by have := mem_range.mp hi; unfold deg at this; omega) hJ)).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_filter]
  have he : (∑ _i ∈ (range (deg k - t k)).filter (fun i => i < J), (1:ℝ)) ≤ J := by
    have hsub : (range (deg k - t k)).filter (fun i => i < J) ⊆ range J :=
      fun _ hi => mem_range.mpr (mem_filter.mp hi).2
    simpa using (sum_le_sum_of_subset_of_nonneg (f:=fun _ => (1:ℝ)) hsub (by intros;norm_num))
  linarith [potential_telescope k hk hu hs.2.1 hs.2.2.2, Nat.cast_nonneg (α:=ℝ) J]
end
end Erdos521
