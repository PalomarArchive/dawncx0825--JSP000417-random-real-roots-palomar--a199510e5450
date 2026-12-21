module
public import F521.ConeWalk
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open MeasureTheory
noncomputable section
namespace Erdos521.Cone

lemma diagonal (k : ℕ) (m : ℤ) :
    tail k m m = p k (2*m)*p k 0 + 2*p k (1+2*m)*p k 1 + p k (2+2*m)*p k 0 := by
  simp only [tail,point,sub_self]
  rw [show m+1-m=1 by omega,show m-(m+1)=-1 by omega,p_neg,
    show m+m=2*m by omega, show m+1+m=1+2*m by omega,
    show m+(m+1)=1+2*m by omega,show m+1+(m+1)=2+2*m by omega]
  ring

lemma survival (k : ℕ) : rademacherMeasure.real (path k) =
    2 * (((k:ℝ)+1)/(k+2) * p k 0 ^ 2 + p k 1 ^ 2) := by
  rw [← top_path,exact_tail,Nat.cast_zero,diagonal]
  simp only [mul_zero,add_zero]
  have h : ((k:ℝ)+2) * p k 2 = k * p k 0 := by simpa using ratio k 0
  field_simp
  linear_combination (p k 0) * h

lemma both_bounds (k : ℕ) :
    4/Real.pi/((k:ℝ)+2) ≤ rademacherMeasure.real (path k) ∧
    rademacherMeasure.real (path k) ≤ 4/Real.pi/((k:ℝ)+1) ∧
    rademacherMeasure.real (path k) ≤ 2/((k:ℝ)+1) := by
  rw [survival]
  obtain ⟨j,rfl|rfl⟩ : ∃ j, k=2*j ∨ k=2*j+1 := ⟨k/2, by omega⟩
  · rw [even_zero, ← show b j = p (2*j) 0 from rfl]
    push_cast
    have ⟨h1,h2,h3⟩ := b_bounds j
    norm_num
    have hm : 0 ≤ 2 * (((2:ℝ)*j+1)/(2*j+2)) := by positivity
    refine ⟨?_,?_,?_⟩
    · have g := mul_le_mul_of_nonneg_left h1 hm
      field_simp at g ⊢
      linarith
    · have g := mul_le_mul_of_nonneg_left h2 hm
      field_simp at g ⊢
      linarith
    · have g := mul_le_mul_of_nonneg_left h3 hm
      field_simp at g
      calc
        _ ≤ 2 / ((2:ℝ)*j+2) := by field_simp; linarith
        _ ≤ _ := by gcongr; linarith
  · rw [(around _).1, even_zero, ← (around (2*j+1)).1,
      show 2*j+1+1=2*(j+1) by omega, ← show b (j+1)=p (2*(j+1)) 0 from rfl]
    have ⟨h1,h2,h3⟩ := b_bounds (j+1)
    push_cast at *
    norm_num
    refine ⟨?_,?_,?_⟩
    · field_simp at h1 ⊢
      linarith
    · calc
        _ ≤ 2 * (2/Real.pi*(2*((j:ℝ)+1)+2)/(2*(j+1)+1)^2) := by linarith
        _ ≤ _ := by field_simp; nlinarith
    · calc
        _ ≤ 2 * (1 / (2*((j:ℝ)+1)+1)) := by linarith
        _ ≤ _ := by field_simp; linarith

lemma crude (k : ℕ) : rademacherMeasure.real (path k) ≤ 2/((k:ℝ)+1) := (both_bounds k).2.2

lemma sharp (k : ℕ) : rademacherMeasure.real (path k) ≤ 4/Real.pi/((k:ℝ)+1) :=
  (both_bounds k).2.1

lemma mass_fall (k : ℕ) (i : ℤ) (hi : 0 ≤ i) :
    p k (i+2) ≤ p k i ∧
    ((k:ℝ)+1) * (p k i - p k (i+2)) ≤ 2 * ((i:ℝ)+1) * p k i := by
  have hi' : 0 ≤ (i:ℝ) := by exact_mod_cast hi
  have hf : 0 ≤ p k i - p k (i+2) := by
    apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < k+i+2 by positivity)
    nlinarith [ratio k i, p_nonneg k i]
  refine ⟨sub_nonneg.mp hf, ?_⟩
  nlinarith [ratio k i]

lemma mass_telescope (k : ℕ) (i : ℤ) (hi : 0 ≤ i) (m : ℕ) :
    p k (i+2*m) ≤ p k i ∧
    ((k:ℝ)+1) * (p k i - p k (i+2*m)) ≤ 2 * m * ((i:ℝ)+m) * p k i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs := mass_fall k (i+2*m) (by omega)
    rw [show i+2*↑(m+1:ℕ) = i+2*m+2 by omega]
    refine ⟨hs.1.trans ih.1, ?_⟩
    have ht := hs.2.trans (mul_le_mul_of_nonneg_left ih.1
      (by have : 0 ≤ (↑(i+2*m:ℤ):ℝ) := by exact_mod_cast (show 0 ≤ i+2*m by omega)
          positivity))
    push_cast at ht ⊢
    linarith [ih.2]
end Erdos521.Cone
