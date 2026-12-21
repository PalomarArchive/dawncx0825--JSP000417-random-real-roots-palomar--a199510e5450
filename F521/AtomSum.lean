module
public import F521.Cross
public import F521.Cylinder

@[expose] public section


open MeasureTheory Filter Finset Real
open scoped BigOperators
namespace Erdos521
noncomputable section
namespace Lattice

def step2 (m i : ℕ) := 2*i + m%2

theorem signed_grid (m : ℕ) (a : ℕ → ℕ) (ω : Signs) (σ : ℝ)
    (hs : σ = 1 ∨ σ = -1)
    (hn : 0 ≤ σ * (∑ i ∈ range m, (a i:ℝ)* sign (ω i))) :
    ∃ j : ℕ, j ≤ ∑ i ∈ range m, a i ∧
      σ * (∑ i ∈ range m, (a i:ℝ) * sign (ω i)) = (step2 (∑ i ∈ range m, a i) j:ℝ) := by
  let M := ∑ i ∈ range m, a i
  let q i := if σ*sign (ω i) = 1 then 0 else a i
  let Q := ∑ i ∈ range m, q i
  have eq : σ * (∑ i ∈ range m, (a i:ℝ)* sign (ω i)) = (M:ℝ) - 2*(Q:ℝ) := by
    unfold M Q
    rw [Nat.cast_sum,Nat.cast_sum,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    unfold q
    rcases hs with l|l <;> cases h : ω i <;> norm_num [sign,l] <;> ring
  have l : 2 * Q ≤ M := by rw [eq] at hn; exact_mod_cast sub_nonneg.mp hn
  let j := (M-2*Q)/2
  refine ⟨j,by change j ≤ M; unfold j; omega,?_⟩
  rw [eq,sub_eq_iff_eq_add]
  change (M:ℝ) = step2 M j + (2:ℝ)*Q
  exact_mod_cast (show M = step2 M j + 2*Q by unfold step2 j; omega)

def tri (k : ℕ) := ∑ i ∈ range (k+2), (k+1-i)
def site (k : ℕ) (σ : ℝ) (j i : ℕ) : Set Signs :=
  {ω | W ω k = -σ * (step2 (tri k) i:ℝ) ∧ S ω k = σ * (step2 (k+2) j:ℝ)}
def net (k : ℕ) (σ : ℝ) : Set Signs :=
  ⋃ j ∈ range (k+2+1), ⋃ i ∈ range (j+1), site k σ j i

theorem represent (k : ℕ) (ω : Signs) (σ : ℝ) (hs : σ = 1 ∨ σ = -1)
    (hw : 0 ≤ -σ * W ω k) (hl : -σ * W ω k < σ*S ω k) : ω ∈ net k σ := by
  have h : 0 ≤ σ * (∑ i ∈ range (k+2), ((1:ℕ):ℝ) * sign (ω i)) := by
    simpa [S] using (hw.trans hl.le)
  obtain ⟨j,jl,sj⟩ := signed_grid (k+2) (fun _ => 1) ω σ hs h
  simp at jl sj
  change σ * S ω k = (step2 (k+2) j:ℝ) at sj
  have hm : -σ=1 ∨ -σ = -1 := by rcases hs with rfl|rfl <;> norm_num
  obtain ⟨i,_,wi⟩ := signed_grid (k+2) (fun i => k+1-i) ω (-σ) hm hw
  change -σ * W ω k = (step2 (tri k) i:ℝ) at wi
  rw [wi,sj] at hl
  have cmp : step2 (tri k) i < step2 (k+2) j := by exact_mod_cast hl
  have ij : i < j+1 := by unfold step2 at cmp; omega
  refine Set.mem_iUnion₂.mpr ⟨j,mem_range.mpr (by omega),Set.mem_iUnion₂.mpr
    ⟨i,mem_range.mpr ij,?_⟩⟩
  change W ω k = -σ * (step2 (tri k) i:ℝ) ∧ S ω k = σ * (step2 (k+2) j:ℝ)
  rw [← sj,← wi]
  rcases hs with rfl|rfl <;> simp

theorem all (k : ℕ) : crossing k ⊆ net k 1 ∪ net k (-1) := by
  intro ω h
  rcases h with ⟨hw,h⟩|⟨hw,h⟩
  · exact Or.inl (represent k ω 1 (Or.inl rfl) (by linarith) (by linarith))
  · exact Or.inr (represent k ω (-1) (Or.inr rfl) (by linarith) (by linarith))

def gaussian (m : ℝ) (j : ℕ) := exp (-8*(j:ℝ)^2/m)

theorem step (m : ℝ) (mp : 0<m) (j : ℕ) (jl : 128 ≤ j) :
    ((j:ℝ)+2)*gaussian m (j+1) ≤ 0.0635*m*(gaussian m j-gaussian m (j+1)) := by
  let t := (16*(j:ℝ)+8)/m
  have gt : gaussian m j = exp t * gaussian m (j+1) := by
    unfold gaussian
    rw [← exp_add]
    congr 1
    unfold t
    push_cast
    ring
  have up : (j:ℝ)+2 ≤ 0.0635*m*t := by
    have jb : (128:ℝ) ≤ j := by exact_mod_cast jl
    unfold t
    field_simp
    linarith
  have g : 0 ≤ gaussian m (j+1) := (exp_pos _).le
  apply (mul_le_mul_of_nonneg_right up g).trans
  rw [gt, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [mul_le_mul_of_nonneg_right (add_one_le_exp t) g]

theorem gauss_sum (m : ℕ) (hm : 100000000 ≤ m) :
    ∑ j ∈ range (m+1), ((j:ℝ)+1)*gaussian m j ≤ 0.064*(m:ℝ) := by
  have ml : (100000000:ℝ) ≤ m := by exact_mod_cast hm
  have mp : (0:ℝ)<m := by linarith
  let f (j : ℕ) := ((j:ℝ)+1)*gaussian m j
  have cut : ∑ j ∈ range 129, f j ≤ 129*129 := by
    apply le_trans (b:=∑ _ ∈ range 129, (129:ℝ))
    · apply sum_le_sum
      intro j hj
      have l : (j:ℝ)+1 ≤ 129 := by exact_mod_cast mem_range.mp hj
      have h : gaussian m j ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) mp.le)
      exact (mul_le_of_le_one_right (by positivity) h).trans l
    norm_num
  let n := m+1-129
  have eq : m+1 = 129 + n := by unfold n; omega
  change ∑ j ∈ range (m+1), f j ≤ _
  rw [eq,sum_range_add]
  have tail : (∑ j ∈ range n, f (129+j)) ≤ 0.0635*m := by
    let G := fun i => gaussian m (128+i)
    apply le_trans (b:=∑ i ∈ range n, 0.0635*m*(G i-G (i+1)))
    · apply sum_le_sum
      intro i _
      have y := step m mp (128+i) (by omega)
      change _ ≤ 0.0635*(m:ℝ)*(gaussian m (128+i)-gaussian m (128+(i+1)))
      rw [show 128+(i+1) = 128+i+1 by omega]
      unfold f
      rw [show 129+i = 128+i+1 by omega, Nat.cast_add _ 1, Nat.cast_one,
        show ((↑(128+i):ℝ)+1)+1 = (↑(128+i):ℝ)+2 by ring]
      exact y
    rw [← mul_sum,sum_range_sub']
    apply mul_le_of_le_one_right (by positivity)
    have h : G 0 ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) mp.le)
    have g : 0 < G n := exp_pos _
    linarith
  linarith

theorem err_small {m : ℝ} (ml : 10^32 ≤ m) :
    (m+1)^2 * exp (-m / 1000000) ≤ 0.00036 / m := by
  have mp : 0 < m := by linarith
  have b := Real.pow_div_factorial_le_exp (m/1000000) (by positivity) 4
  norm_num [Nat.factorial] at b
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ (exp_pos _) mp]
  have t : (m+1)^2 ≤ (2*m)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
  apply (mul_le_mul_of_nonneg_right t mp.le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 0.00036))
  linarith [mul_le_mul_of_nonneg_right ml (pow_nonneg mp.le 3),pow_nonneg mp.le 3]

theorem total_bound (m : ℕ) (ml : (10:ℝ)^32 ≤ m) :
    ∑ j ∈ range (m+1), ((j:ℝ)+1) *
      ((2.26:ℝ)/(m:ℝ)^2*gaussian m j + Real.exp (-(m:ℝ)/1000000)) ≤
        (0.145:ℝ)/m := by
  have hm : 100000000 ≤ m := by exact_mod_cast (show (100000000:ℝ) ≤ m by linarith)
  have mp : 0 < (m:ℝ) := by linarith
  simp_rw [mul_add, mul_left_comm ((_:ℝ)+1) ((2.26:ℝ)/(m:ℝ)^2)]
  rw [sum_add_distrib, ← mul_sum, ← sum_mul]
  have size : (∑ j ∈ range (m+1), ((j:ℝ)+1)) ≤ ((m:ℝ)+1)^2 := by
    apply le_trans (b:=∑ _ ∈ range (m+1), ((m:ℝ)+1))
    · apply sum_le_sum
      intro j hj
      exact add_le_add_left (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hj))) _
    simp [sq,mul_add]
  have u := (mul_le_mul_of_nonneg_right size (exp_pos _).le).trans (err_small ml)
  have g := mul_le_mul_of_nonneg_left (gauss_sum m hm) (by positivity : 0 ≤ (2.26:ℝ)/(m:ℝ)^2)
  apply (add_le_add g u).trans
  field_simp
  norm_num

theorem half (k : ℕ) (ml : (10:ℝ)^32 ≤ (k:ℝ)+2)
    (h : ∀ w s : ℝ, w*s ≤ 0 →
      rademacherMeasure.real {ω | W ω k = w ∧ S ω k = s} ≤
      (2.26 : ℝ)/((k:ℝ)+2)^2 * Real.exp (-2*s^2/((k:ℝ)+2)) +
      Real.exp (-((k:ℝ)+2)/1000000)) (σ : ℝ) (hs : σ = 1 ∨ σ = -1) :
    rademacherMeasure.real (net k σ) ≤ (0.145:ℝ)/((k:ℝ)+2) := by
  let m := k+2
  have eq : (m:ℝ) = (k:ℝ)+2 := by unfold m; push_cast; rfl
  rw [← eq] at h ml ⊢
  unfold net
  apply (measureReal_biUnion_finset_le _ _).trans
  apply le_trans _ (total_bound m ml)
  apply sum_le_sum
  intro j _
  apply (measureReal_biUnion_finset_le _ _).trans
  have term (i : ℕ) : rademacherMeasure.real (site k σ j i) ≤
      (2.26:ℝ)/(m:ℝ)^2*gaussian m j + Real.exp (-(m:ℝ)/1000000) := by
    have u : -σ * (step2 (tri k) i:ℝ) * (σ * (step2 (k+2) j:ℝ)) ≤ 0 := by
      rcases hs with rfl|rfl <;> simp <;> nlinarith [show (0:ℝ) ≤
        (step2 (tri k) i:ℝ) * (step2 (k+2) j:ℝ) by positivity]
    apply (h _ _ u).trans
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_monotone
    apply div_le_div_of_nonneg_right _ (by positivity)
    have l : 2*(j:ℝ) ≤ step2 (k+2) j := by
      exact_mod_cast (show 2*j ≤ step2 (k+2) j by unfold step2; omega)
    have st : σ^2 = 1 := by rcases hs with rfl|rfl <;> norm_num
    rw [mul_pow,st]
    nlinarith [pow_le_pow_left₀ (by positivity) l 2]
  apply (sum_le_sum (fun i (_ : i ∈ range (j+1)) => term i)).trans
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

end Lattice

theorem crossing_of_atoms
    (h : ∀ᶠ k : ℕ in atTop, ∀ w s : ℝ, w*s ≤ 0 →
      rademacherMeasure.real {ω | W ω k = w ∧ S ω k = s} ≤
      (2.26 : ℝ)/((k:ℝ)+2)^2 * Real.exp (-2*s^2/((k:ℝ)+2)) +
      Real.exp (-((k:ℝ)+2)/1000000)) :
    ∀ᶠ k : ℕ in atTop, rademacherMeasure.real (crossing k) ≤
      (29/100 : ℝ) / ((k : ℝ) + 2) := by
  filter_upwards [h, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (10^32))]
    with k hk ml
  have big : (10:ℝ)^32 ≤ (k:ℝ)+2 := ml.trans (by linarith)
  apply (measureReal_mono (Lattice.all k)).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add (Lattice.half k big hk 1 (Or.inl rfl))
    (Lattice.half k big hk (-1) (Or.inr rfl))).trans
  exact le_of_eq (by ring)
end
end Erdos521
