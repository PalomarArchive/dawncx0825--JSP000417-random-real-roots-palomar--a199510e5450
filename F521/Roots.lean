module
public import F521.Smooth
public import F521.Cross

@[expose] public section

open SignRank Polynomial Finset
namespace Erdos521
noncomputable section
def alt (ω : Signs) (i : ℕ) := if i % 2 = 0 then !ω i else ω i
def digits (ω : Signs) (i : ℕ) := sign (ω i)
def block (ω : Signs) (m : ℕ) := ∑ i ∈ range m, digits ω i

theorem digits_alt (ω : Signs) (i : ℕ) :
    digits (alt ω) i = -(digits ω i) * (-1:ℝ)^i := by
  unfold alt digits
  rcases Nat.even_or_odd i with h|h
  · simp [h.neg_one_pow, Nat.even_iff.mp h]
    cases ω i <;> simp [sign]
  · simp [h.neg_one_pow,Nat.odd_iff.mp h]

theorem lp_coeff (ω : Signs) (n i : ℕ) :
    (littlewoodPolynomial ω n).coeff i = if i ≤ n then digits ω i else 0 := by
  simp [littlewoodPolynomial,finsetSum_coeff,coeff_monomial,digits]

theorem lp_alt (ω : Signs) (n : ℕ) :
    littlewoodPolynomial (alt ω) n = -((littlewoodPolynomial ω n).comp (-X)) := by
  ext i
  rw [show (-X : ℝ[X]) = C (-1) * X by simp, coeff_neg, comp_C_mul_X_coeff,
    lp_coeff, lp_coeff,digits_alt]
  split <;> ring

theorem roots_both (ω : Signs) (n : ℕ) :
    total ω n = (littlewoodPolynomial ω n).roots.countP (0 < ·) +
      (littlewoodPolynomial (alt ω) n).roots.countP (0 < ·) := by
  let P := littlewoodPolynomial ω n
  have ne : P.coeff 0 ≠ 0 := by
    simp only [P,lp_coeff,Nat.zero_le, ↓reduceIte,digits]
    cases ω 0 <;> norm_num [sign]
  have hp : P ≠ 0 := fun e => ne (by simp [e])
  have hn : 0 ∉ P.roots := by
    rw [mem_roots hp,IsRoot.def]
    simpa [coeff_zero_eq_eval_zero] using ne
  rw [lp_alt,roots_neg,roots_comp_neg_X,Multiset.countP_map,Multiset.countP_eq_card_filter]
  have e : (P.roots.filter (fun x => 0 < -x)) = P.roots.filter (fun x => ¬ 0 < x) := by
    apply Multiset.filter_congr
    intro x h
    have hx : x ≠ 0 := by rintro rfl; contradiction
    simp only [Left.neg_pos_iff, not_lt]
    exact ⟨le_of_lt, fun l => lt_of_le_of_ne l hx⟩
  change P.roots.card = _
  rw [← Multiset.card_add]
  change P.roots.card = (P.roots.filter (fun x => 0 < x) + P.roots.filter (fun x => 0 < -x)).card
  rw [e, Multiset.filter_add_not]

theorem weight_identity (ω : Signs) (k : ℕ) :
    cum (cum (digits ω)) k = W ω k := by
  have eq (j : ℕ) : W ω j = ∑ i ∈ range (j+1), ((j+1-i : ℕ) : ℝ) * digits ω i := by
    unfold W
    rw [sum_range_succ]
    simp [digits]
  induction k with
  | zero => simp [eq,cum]
  | succ k ih =>
    have hs : cum (cum (digits ω)) (k+1) = cum (cum (digits ω)) k + cum (digits ω) (k+1) :=
      sum_range_succ _ _
    rw [hs,ih,eq,eq]
    unfold cum
    rw [sum_range_succ _ (k+1),sum_range_succ _ (k+1),← add_assoc,← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have hilt := mem_range.mp hi
      rw [Nat.cast_sub (show i ≤ k+1 by omega), Nat.cast_sub (show i ≤ k+1+1 by omega)]
      push_cast
      ring
    · simp

theorem variation_cost (ω : Signs) (n p : ℕ) (hp : p ≤ n) :
    (cost (cum (cum (littlewoodPolynomial ω n).coeff)) p : ℝ) =
      ∑ k ∈ range p, (crossing k).indicator 1 ω := by
  classical
  have c (i : ℕ) (hi : i ≤ n) :
      cum (cum (littlewoodPolynomial ω n).coeff) i = cum (cum (digits ω)) i := by
    refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
    simp at hj hk
    rw [lp_coeff,ite_eq_left (by omega)]
  rw [cost,Nat.cast_sum]
  refine sum_congr rfl fun k hk => ?_
  have h := mem_range.mp hk
  have est : cum (cum (digits ω)) (k+1) = W ω k + S ω k := by
    rw [← weight_identity]
    exact sum_range_succ _ _
  rw [c k (by omega), c (k+1) (by omega),est,weight_identity]
  simp only [change,Set.indicator_apply,crossing,Set.mem_ofPred_eq,Pi.one_apply]
  split <;> simp_all

def Admissible (ω : Signs) (n p : ℕ) : Prop :=
  (∀ i, p ≤ i → i ≤ n → 1 ≤ block ω (i+1)) ∧
  (∀ i ≤ n+1, 0 ≤ ∑ j ∈ range i, digits ω (n-j))

theorem polynomial_flank {ω : Signs} {n p : ℕ} (hp : p ≤ n)
    (h : Admissible ω n p) : Flank (littlewoodPolynomial ω n).coeff p n := by
  constructor
  · intro i hi
    apply (h.1 (min i n) (by omega) (by omega)).trans_eq
    unfold cum block
    simp only [lp_coeff, ← sum_filter]
    congr 1
    ext j
    simp
  · intro l j hj
    by_cases hl : l ≤ n+1
    · have t := h.2 (n+1-l) (by omega)
      rw [← Nat.Ico_zero_eq_range,sum_Ico_reflect _ _ (show n+1-l ≤ n+1 by omega),
        Nat.sub_sub_self hl, Nat.sub_zero] at t
      simp only [lp_coeff,← sum_filter]
      have e : (Ico l (j+1)).filter (fun i => i ≤ n) = Ico l (n+1) := by
        ext i
        simp
        omega
      rwa [e]
    · apply sum_nonneg
      intro i hi
      have := (mem_Ico.mp hi).1
      simp [lp_coeff,show ¬ i ≤ n by omega]

theorem bound_total {ω : Signs} {n p : ℕ} (hp : p ≤ n)
    (h : Admissible ω n p) (h' : Admissible (alt ω) n p) :
    (total ω n : ℝ) ≤
      (∑ k ∈ range p, (crossing k).indicator 1 ω) +
      (∑ k ∈ range p, (crossing k).indicator 1 (alt ω)) + 2 := by
  have t := Nat.add_le_add (geom_twice _ (polynomial_flank hp h))
    (geom_twice _ (polynomial_flank hp h'))
  rw [roots_both,← variation_cost ω n p hp,← variation_cost (alt ω) n p hp]
  exact_mod_cast (show _ ≤ _ + _ + 2 from t.trans (by omega))
end
end Erdos521
