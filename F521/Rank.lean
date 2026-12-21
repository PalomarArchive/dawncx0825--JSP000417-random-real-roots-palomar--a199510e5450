module
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section


open Polynomial Finset
namespace SignRank

/-- Any increasing rank pays for the variation if it increases strictly
between consecutive nonzero coefficients of opposite signs. -/
theorem budget (P : ℝ[X]) (r : ℕ → ℕ) (mono : Monotone r)
    (jump : ∀ i j, i < j → P.coeff i * P.coeff j < 0 →
      (∀ k, i < k → k < j → P.coeff k = 0) → r i < r j) :
    P.signVariations ≤ r P.natDegree := by
  by_cases hp : P = 0
  · simp [hp]
  rw [signVariations_eq_eraseLead_add_ite hp]
  by_cases hz : P.eraseLead = 0
  · have h := leadingCoeff_ne_zero.mpr hp
    simp [hz, h]
  have lt := lt_natDegree_of_mem_eraseLead_support (natDegree_mem_support_of_nonzero hz)
  have h := budget P.eraseLead r mono (by
    intro i j hij hneg gaps
    have hj : j < P.natDegree := lt_natDegree_of_mem_eraseLead_support
      (mem_support_iff.mpr (by intro he; rw [he,mul_zero] at hneg; exact lt_irrefl _ hneg))
    rw [eraseLead_coeff_of_ne _ (hij.trans hj).ne, eraseLead_coeff_of_ne _ hj.ne] at hneg
    exact jump i j hij hneg fun k hik hkj =>
      (eraseLead_coeff_of_ne _ (hkj.trans hj).ne).symm.trans (gaps k hik hkj))
  split
  · rename_i hop
    refine Nat.succ_le_of_lt (h.trans_lt (jump _ _ lt ?_ ?_))
    · rw [← eraseLead_coeff_of_ne _ lt.ne]
      change P.eraseLead.leadingCoeff * P.leadingCoeff < 0
      rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp) with hn | hn <;>
        rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hz) with he | he
      · rw [sign_neg hn, sign_neg he] at hop; contradiction
      · exact mul_neg_of_pos_of_neg he hn
      · exact mul_neg_of_neg_of_pos he hn
      · rw [sign_pos hn, sign_pos he] at hop; contradiction
    · intro k hk hkd
      rw [← eraseLead_coeff_of_ne _ hkd.ne]
      exact coeff_eq_zero_of_natDegree_lt hk
  · exact h.trans (mono lt.le)
termination_by P.natDegree

noncomputable def change (x y : ℝ) : ℕ :=
  if (x ≤ 0 ∧ 0 < y) ∨ (0 ≤ x ∧ y < 0) then 1 else 0

noncomputable def cost (b : ℕ → ℝ) (p : ℕ) :=
  ∑ k ∈ range p, change (b k) (b (k+1))

theorem cost_mono (b : ℕ → ℝ) : Monotone (cost b) :=
  fun _ _ h => sum_le_sum_of_subset (range_mono h)

theorem charged (P : ℝ[X]) (p : ℕ)
    (stable : ∀ k j : ℕ, p ≤ k → k < j → 0 ≤ P.coeff k → 0 ≤ P.coeff j) :
    P.signVariations ≤ cost P.coeff p + 1 := by
  classical
  let A (n : ℕ) := ∃ k, p ≤ k ∧ k ≤ n ∧ 0 < P.coeff k
  let r (n : ℕ) := cost P.coeff (min p n) + if A n then 1 else 0
  have mono : Monotone r := by
    intro i j hij
    refine Nat.add_le_add (cost_mono _ (min_le_min_left _ hij)) ?_
    by_cases ha : A i
    · obtain ⟨k,hk,hki,h⟩ := ha
      have hj : A j := ⟨k,hk,hki.trans hij,h⟩
      simp [hj]; split <;> omega
    · simp [ha]
  have step : ∀ i j, i < j → P.coeff i * P.coeff j < 0 →
      (∀ k, i < k → k < j → P.coeff k = 0) → r i < r j := by
    intro i j hij ho gap
    have opp := mul_neg_iff.mp ho
    have c : change (P.coeff (j-1)) (P.coeff j) = 1 := by
      unfold change
      apply ite_eq_left
      rcases opp with ⟨hi,hj⟩ | ⟨hi,hj⟩
      · right
        refine ⟨?_,hj⟩
        by_cases h : i = j-1
        · exact h ▸ hi.le
        · rw [gap _ (by omega) (by omega)]
      · left
        refine ⟨?_,hj⟩
        by_cases h : i = j-1
        · exact h ▸ hi.le
        · rw [gap _ (by omega) (by omega)]
    by_cases hj : j ≤ p
    · have hi : ¬ A i := by unfold A; omega
      unfold r
      rw [min_eq_right (hij.le.trans hj),min_eq_right hj,ite_eq_right hi]
      have hc : cost P.coeff j = cost P.coeff (j-1) + 1 := by
        obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
        simp only [cost, sum_range_succ, Nat.succ_sub_one] at c ⊢
        rw [c]
      have := cost_mono P.coeff (show i ≤ j-1 by omega)
      omega
    · have hjpos : 0 < P.coeff j := by
        rcases opp with ⟨hi,hj'⟩ | ⟨_,hj'⟩
        · have hp : 0 ≤ P.coeff (j-1) := by
            by_cases he : i = j - 1
            · exact he ▸ hi.le
            · rw [gap _ (by omega) (by omega)]
          exact False.elim ((stable _ _ (by omega) (by omega) hp).not_gt hj')
        · exact hj'
      have ha : A j := ⟨j,by omega,le_rfl,hjpos⟩
      have hn : ¬ A i := by
        rintro ⟨k,hk,hki,h⟩
        have hi : 0 ≤ P.coeff i := by
          rcases hki.eq_or_lt with hki | hki
          · exact hki ▸ h.le
          · exact stable k i hk hki h.le
        exact (mul_nonneg hi hjpos.le).not_gt ho
      unfold r
      rw [ite_eq_right hn, ite_eq_left ha]
      exact Nat.lt_succ_of_le (cost_mono _ (min_le_min_left _ hij.le))
  refine (budget P r mono step).trans ?_
  exact Nat.add_le_add (cost_mono _ (min_le_left _ _)) (by split <;> omega)
end SignRank
