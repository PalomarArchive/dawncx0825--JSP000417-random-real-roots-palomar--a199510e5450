module
public import F521.Terminal
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section


open Filter Real
noncomputable section
namespace Erdos521

def t (k : ℕ) := ⌊(deg k : ℝ) ^ (19/20:ℝ)⌋₊
def m (k : ℕ) := ⌈(deg k : ℝ) ^ (39/80:ℝ)⌉₊

lemma degree_large : Tendsto (fun k => (deg k : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
  intro k
  exact_mod_cast (show k ≤ deg k by unfold deg; omega)

lemma degree_power {s : ℝ} (hs : 0 < s) :
    Tendsto (fun k => (deg k : ℝ)^s) atTop atTop :=
  (tendsto_rpow_atTop hs).comp degree_large

lemma t_grows : Tendsto t atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [(degree_power (s := 19/20) (by norm_num)).eventually (eventually_ge_atTop (a:ℝ))]
  intro k hk
  exact Nat.le_floor hk

lemma small_threshold {k : ℕ} (hk : 3 ≤ k) (h : 120000 ≤ (deg k:ℝ)^(1/40:ℝ)) :
    (m k : ℝ)^2 ≤ (k:ℝ)/10000 := by
  let n : ℝ := deg k
  have hn : n = 2*k+3 := by simp [n,deg]
  have hp : 1 ≤ n := by rw [hn]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have h1 : 1 ≤ n^(39/80:ℝ) := one_le_rpow hp (by norm_num)
  have h2 : (m k : ℝ) ≤ 2*n^(39/80:ℝ) := by
    unfold m
    exact (Nat.ceil_lt_add_one ((show (0:ℝ) ≤ 1 by norm_num).trans h1)).le.trans (by linarith)
  have h3 : (n^(39/80:ℝ))^2 * n^(1/40:ℝ) = n := by
    rw [← rpow_mul_natCast (show 0 ≤ n by linarith), ← rpow_add (show 0 < n by linarith)]
    norm_num
  have h4 := mul_le_mul_of_nonneg_left h (sq_nonneg (n^(39/80:ℝ)))
  change _ ≤ _ * n ^ (1/40:ℝ) at h4
  rw [h3] at h4
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2]

lemma scale_floor (k : ℕ) : (t k:ℝ) ≤ (deg k : ℝ)^(19/20:ℝ) ∧ t k ≤ deg k := by
  have hp : 1 ≤ (deg k : ℝ) := by exact_mod_cast (show 1 ≤ deg k by unfold deg; omega)
  have h : (t k:ℝ) ≤ (deg k : ℝ)^(19/20:ℝ) := Nat.floor_le (by positivity)
  have g := h.trans (rpow_le_rpow_of_exponent_le hp (show (19/20:ℝ) ≤ 1 by norm_num))
  rw [rpow_one] at g
  exact ⟨h, by exact_mod_cast g⟩

lemma log_floor {k : ℕ} (hk : 8 ≤ t k) :
    (19/20 : ℝ)*log (deg k) - 1 ≤ log ((t k:ℝ) - 3) := by
  have hpos : 0 < (deg k : ℝ) := by exact_mod_cast (show 0 < deg k by unfold deg; omega)
  have h8 : (8:ℝ) ≤ t k := by exact_mod_cast hk
  have hfloor : (deg k:ℝ)^(19/20:ℝ) < (t k:ℝ)+1 := Nat.lt_floor_add_one _
  have h := log_le_log (rpow_pos_of_pos hpos (19/20:ℝ))
    (show (deg k:ℝ)^(19/20:ℝ) ≤ ((t k:ℝ)-3)*2 by linarith)
  rw [log_rpow hpos, log_mul (by linarith) (by norm_num)] at h
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

lemma tiny_exp {k : ℕ} (hk : 8 ≤ t k)
    (hh : 40000 ≤ exp ((deg k:ℝ)^(1/40:ℝ)) / ((deg k:ℝ)^(1/40:ℝ))^(80:ℝ)) :
    2*(((t k:ℝ)+1)*exp (-((m k:ℝ)^2) / (t k:ℝ))) ≤ (0.0001:ℝ)/((k:ℝ)+1) := by
  let n : ℝ := deg k
  let x := n^(1/40:ℝ)
  have hn : n = 2*k+3 := by simp [n,deg]
  have hp : 0 < n := by rw [hn]; positivity
  have h8 : (8:ℝ) ≤ t k := by exact_mod_cast hk
  have ht : 0 < (t k:ℝ) := by linarith
  have h1 : x * (t k:ℝ) ≤ (m k:ℝ)^2 := by
    calc
      _ ≤ x * n^(19/20:ℝ) := mul_le_mul_of_nonneg_left (scale_floor k).1 (by unfold x; positivity)
      _ = (n^(39/80:ℝ))^2 := by
        unfold x
        rw [← rpow_add hp, ← rpow_mul_natCast hp.le]
        norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 2
  have h2 : x^(80:ℝ) = n^2 := by
    unfold x
    rw [← rpow_mul hp.le,show (1/40:ℝ)*80=2 by norm_num,rpow_two]
  change 40000 ≤ exp x / x^(80:ℝ) at hh
  rw [h2,le_div_iff₀ (by positivity)] at hh
  have h3 := hh.trans (exp_le_exp.mpr ((le_div_iff₀ ht).mpr h1))
  rw [neg_div, exp_neg, le_div_iff₀ (by positivity), ← div_eq_mul_inv]
  have ht' : (t k:ℝ) ≤ n := by unfold n; exact_mod_cast (scale_floor k).2
  have h4 : ((t k:ℝ)+1)*((k:ℝ)+1) ≤ (2*n)*n := by
    have hb : (0:ℝ) ≤ k := Nat.cast_nonneg _
    gcongr <;> linarith
  field_simp
  linarith

theorem lim_scale : ∀ᶠ k : ℕ in atTop, (m k : ℝ)^2 ≤ (k:ℝ)/10000 ∧ t k ≤ deg k ∧
    2*(((t k:ℝ)+1)*Real.exp (-((m k:ℝ)^2) / (t k:ℝ))) ≤ (0.0001:ℝ)/((k:ℝ)+1) ∧
    (19/20 : ℝ)*Real.log (deg k) - 1 ≤ Real.log ((t k:ℝ) - 3) := by
  have h := degree_power (s := 1/40) (by norm_num)
  filter_upwards [eventually_ge_atTop 3, h.eventually (eventually_ge_atTop 120000),
    t_grows.eventually (eventually_ge_atTop 8),
    ((tendsto_exp_div_rpow_atTop 80).comp h).eventually (eventually_ge_atTop 40000)] with k hk hx ht he
  exact ⟨small_threshold hk hx, (scale_floor k).2, tiny_exp ht he, log_floor ht⟩

end Erdos521
