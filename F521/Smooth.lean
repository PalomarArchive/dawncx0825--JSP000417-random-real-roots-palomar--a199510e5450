module
public import F521.Rank

@[expose] public section

open Polynomial Finset
noncomputable section
namespace SignRank

def cum (b : ℕ → ℝ) (i : ℕ) := ∑ k ∈ range (i+1), b k

def box (M : ℕ) : ℝ[X] := ∑ k ∈ range (M+1), X^k

theorem box_ne (M : ℕ) : box M ≠ 0 := by
  have h : (box M).eval 1 ≠ 0 := by
    simp [box,eval_finsetSum]
    positivity
  exact fun e => h (by simp [e])

theorem box_coeff (P : ℝ[X]) (M k : ℕ) :
    (P * box M).coeff k = ∑ j ∈ Ico (k-M) (k+1), P.coeff j := by
  simp only [box, Finset.mul_sum, finsetSum_coeff, coeff_mul_X_pow']
  rw [← sum_filter]
  have e : (range (M+1)).filter (fun i => i ≤ k) = Ico 0 (min M k + 1) := by
    ext i
    simp
  rw [e, sum_Ico_reflect P.coeff _ (show min M k+1 ≤ k+1 by omega)]
  congr 2
  omega

theorem box_low (P : ℝ[X]) {M k : ℕ} (h : k ≤ M) :
    (P * box M).coeff k = cum P.coeff k := by
  rw [box_coeff, Nat.sub_eq_zero_of_le h, Nat.Ico_zero_eq_range]
  rfl

theorem stable_box (P : ℝ[X]) (p M : ℕ)
    (hM : p + (∑ i ∈ range p, |P.coeff i|) ≤ (M : ℝ))
    (hp : ∀ i, p ≤ i → 0 ≤ P.coeff i)
    (hq : ∀ i, p ≤ i → i < M → 1 ≤ P.coeff i) :
    ∀ k j, p ≤ k → k < j →
      0 ≤ (P * box M).coeff k → 0 ≤ (P * box M).coeff j := by
  have hpm : p ≤ M := by
    have h : (0:ℝ) ≤ ∑ i ∈ range p, |P.coeff i| := by positivity
    exact_mod_cast (show (p:ℝ) ≤ M by linarith)
  intro k j hk hkj ha
  by_cases hj : j ≤ M
  · rw [box_low P (hkj.le.trans hj)] at ha
    rw [box_low P hj]
    refine ha.trans ?_
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      fun i _ hi => hp i (by simp at hi; omega)
  rw [box_coeff]
  by_cases ht : p ≤ j-M
  · exact sum_nonneg fun i hi => hp i (ht.trans (mem_Ico.mp hi).1)
  have h1 : -(∑ i ∈ range p, |P.coeff i|) ≤ ∑ i ∈ Ico (j-M) p, P.coeff i := by
    apply neg_le.mpr
    rw [← sum_neg_distrib]
    refine le_trans (sum_le_sum (g := fun i => |P.coeff i|) (fun i _ => neg_le_abs _)) ?_
    exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
      (fun _ _ _ => abs_nonneg _)
  have h2 : (M:ℝ) - p ≤ ∑ i ∈ Ico p M, P.coeff i := by
    have b : (M:ℝ) - p = ∑ _i ∈ Ico p M, (1:ℝ) := by simp [Nat.cast_sub hpm]
    exact b.trans_le (sum_le_sum fun i hi => hq i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
  rw [← sum_Ico_consecutive _ (show j-M ≤ p by omega) (show p ≤ j+1 by omega),
    ← sum_Ico_consecutive _ hpm (show M ≤ j+1 by omega)]
  have h3 : 0 ≤ ∑ i ∈ Ico M (j+1), P.coeff i :=
    sum_nonneg fun i hi => hp i (hpm.trans (mem_Ico.mp hi).1)
  linarith

/-- A condition on a string, allowing arbitrary zero extension on the right. -/
structure Flank (b : ℕ → ℝ) (p n : ℕ) : Prop where
  forward : ∀ i, p ≤ i → 1 ≤ cum b i
  backward : ∀ l j, n ≤ j → 0 ≤ ∑ i ∈ Ico l (j+1), b i

theorem geom_twice (P : ℝ[X]) {p n : ℕ} (f : Flank P.coeff p n) :
    P.roots.countP (0 < ·) ≤ cost (cum (cum P.coeff)) p + 1 := by
  by_cases he : P = 0
  · simp [he]
  obtain ⟨a,ha⟩ := exists_nat_gt ((p:ℝ) + ∑ i ∈ range p, |cum P.coeff i|)
  let M := a + n + p
  have hpm : p ≤ M := by unfold M; omega
  let B := P * box M
  have uq (i : ℕ) (hi : i ≤ M) : B.coeff i = cum P.coeff i := box_low P hi
  have hB : ∀ i, p ≤ i → 0 ≤ B.coeff i := by
    intro i hi
    by_cases h : i ≤ M
    · rw [uq i h]
      exact zero_le_one.trans (f.forward i hi)
    · unfold B
      rw [box_coeff]
      exact f.backward _ _ (by unfold M at h; omega)
  have hC := stable_box B p M (by
    have e : (∑ i ∈ range p, |B.coeff i|) = ∑ i ∈ range p, |cum P.coeff i| :=
      sum_congr rfl fun i hi => by rw [uq i ((mem_range.mp hi).le.trans hpm)]
    rw [e]
    exact ha.le.trans (Nat.cast_le.mpr (by unfold M; omega)))
    hB (fun i hi h => (uq i h.le).symm ▸ f.forward i hi)
  have hz : B ≠ 0 := mul_ne_zero he (box_ne _)
  have hr := (roots_countP_pos_le_signVariations (B * box M)).trans (charged _ p hC)
  rw [roots_mul (mul_ne_zero hz (box_ne _)), Multiset.countP_add,
    show B.roots = P.roots + (box M).roots from roots_mul hz, Multiset.countP_add] at hr
  have e : cost (B * box M).coeff p = cost (cum (cum P.coeff)) p := by
    have aux : ∀ i ≤ p, (B * box M).coeff i = cum (cum P.coeff) i := by
      intro i hi
      rw [box_low _ (hi.trans hpm)]
      exact sum_congr rfl fun j hj => uq _ ((Nat.le_of_lt_succ (mem_range.mp hj)).trans (hi.trans hpm))
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [aux i h.le, aux (i+1) h]
  rw [e] at hr
  omega
end SignRank
