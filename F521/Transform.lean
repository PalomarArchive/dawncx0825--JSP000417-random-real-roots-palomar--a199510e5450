module
public import F521.Cylinder
public import F521.Roots
public import F521.ConeDefs

@[expose] public section

open MeasureTheory Finset Filter ProbabilityTheory
namespace Erdos521

def back (n : ℕ) (ω : Signs) (i : ℕ) := ω (if i ≤ n then n - i else i)
def skip (ω : Signs) (i : ℕ) := ω (i+4)
def start : Set Signs := {ω | ω 0 = true ∧ ω 1 = true ∧ ω 2 = true ∧ ω 3 = false}

theorem back_at (n : ℕ) (ω : Signs) {i : ℕ} (hi : i ≤ n) : back n ω i = ω (n-i) :=
  congrArg ω (ite_eq_left hi)

theorem shuffle {f : ℕ → ℕ} (hf : Function.Injective f) :
    MeasurePreserving (fun ω : Signs => ω ∘ f) rademacherMeasure rademacherMeasure := by
  have hm (i : ℕ) : Measurable (fun ω : Signs => ω (f i)) := measurable_pi_apply _
  refine ⟨Measurable.of_eval hm, ?_⟩
  have h := (iIndepFun_iff_map_fun_eq_infinitePi_map hm).mp (coins_indep.precomp hf)
  unfold rademacherMeasure at h ⊢
  simpa only [Function.comp_def,Measure.infinitePi_map_eval] using h

theorem back_law (n : ℕ) :
    MeasurePreserving (back n) rademacherMeasure rademacherMeasure := by
  refine shuffle (f := fun i => if i ≤ n then n-i else i) ?_
  intro i j h
  dsimp at h
  split at h <;> split at h <;> omega

theorem skip_law : MeasurePreserving skip rademacherMeasure rademacherMeasure :=
  shuffle (f := fun i => i+4) (by intro i j h; simpa using h)

theorem alt_law : MeasurePreserving alt rademacherMeasure rademacherMeasure := by
  let f (i : ℕ) (b : Bool) := if i % 2 = 0 then !b else b
  have h (i : ℕ) : fairCoin.map (f i) = fairCoin := by
    have hm := measurable_of_countable (f i)
    unfold fairCoin
    rw [Measure.map_smul _ hm.aemeasurable,Measure.map_add _ _ hm,
      Measure.map_dirac,Measure.map_dirac]
    by_cases e : i % 2 = 0 <;> simp [f,e,add_comm]
  refine ⟨Measurable.of_eval (fun i => (measurable_of_countable (f i)).comp (measurable_pi_apply i)),?_⟩
  unfold rademacherMeasure
  exact (Measure.infinitePi_map_pi (fun _ : ℕ => fairCoin)
    (f := f) (fun _ => measurable_of_countable _)).trans (by simp only [h])

theorem start_read : Reads (range 4) start := by
  intro ω τ he
  simp [start,he 0 (by decide),he 1 (by decide),he 2 (by decide),he 3 (by decide)]

theorem start_mass : rademacherMeasure.real start = 1/16 := by
  have h := measure_pair 0 Set.univ (by simp) true true
  simp only [Set.mem_univ,true_and, Nat.mul_zero, Nat.zero_add,probReal_univ] at h
  have h' := measure_pair 1 {ω | ω 0 = true ∧ ω 1 = true}
    (by intro ω τ he; simp [he 0 (by decide), he 1 (by decide)]) true false
  rw [h] at h'
  convert h' using 1
  · congr 1; ext ω; simp [start,and_assoc]
  · norm_num

theorem read_path (k : ℕ) : Reads (range (2*k)) (Cone.path k) := by
  intro ω τ he
  have h (i : ℕ) (hi : i ≤ k) : Cone.u ω i = Cone.u τ i ∧ Cone.v ω i = Cone.v τ i := by
    constructor <;> refine sum_congr rfl fun j hj => ?_ <;>
      have lt := mem_range.mp hj <;>
      rw [he (2*j) (mem_range.mpr (by omega)),he (2*j+1) (mem_range.mpr (by omega))]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [(h i hi).1,(h i hi).2]

def ends (k m : ℕ) := Cone.path k \ Cone.bad k m

theorem ends_iff (k m : ℕ) (ω : Signs) : ω ∈ ends k m ↔ ω ∈ Cone.path k ∧
    (m:ℝ) ≤ Cone.u ω k ∧ (m:ℝ) ≤ Cone.v ω k := by
  simp only [ends,Set.mem_sdiff,Cone.bad,Set.mem_ofPred_eq,not_and,not_or,not_lt]
  tauto

theorem read_ends (k m : ℕ) : Reads (range (2*k)) (ends k m) := by
  intro ω τ he
  have h : Cone.u ω k = Cone.u τ k ∧ Cone.v ω k = Cone.v τ k := by
    constructor <;> refine sum_congr rfl fun j hj => ?_ <;>
      have lt := mem_range.mp hj <;>
      rw [he (2*j) (mem_range.mpr (by omega)),he (2*j+1) (mem_range.mpr (by omega))]
  rw [ends_iff, ends_iff, read_path k ω τ he,h.1,h.2]

def anchor (A : Set Signs) := start ∩ skip ⁻¹' A

theorem anchor_read {A : Set Signs} {k : ℕ} (ha : Reads (range k) A) :
    Reads (range (k+4)) (anchor A) := by
  intro ω τ he
  apply and_congr
  · exact start_read ω τ fun i hi => he i (mem_range.mpr (by have := mem_range.mp hi; omega))
  · exact ha (skip ω) (skip τ) fun i hi => he _ (mem_range.mpr (by have := mem_range.mp hi; omega))

theorem anchor_mass {A : Set Signs} {k : ℕ} (ha : Reads (range k) A) :
    rademacherMeasure.real (anchor A) = 1/16 * rademacherMeasure.real A := by
  have hs : Reads (Ico 4 (k+4)) (skip ⁻¹' A) := by
    intro ω τ he
    exact ha (skip ω) (skip τ) fun i hi => he _ (mem_Ico.mpr (by have := mem_range.mp hi; omega))
  have hd : Disjoint (range 4) (Ico 4 (k+4)) := by
    rw [disjoint_left]
    intro i hi hj
    exact Nat.not_le_of_lt (mem_range.mp hi) (mem_Ico.mp hj).1
  rw [anchor,start_read.product hs hd,start_mass,skip_law.measureReal_preimage ha.meas.nullMeasurableSet]

theorem back_read {A : Set Signs} {l n : ℕ} (h : l ≤ n+1) (ha : Reads (range l) A) :
    Reads (Ico (n+1-l) (n+1)) (back n ⁻¹' A) := by
  intro ω τ he
  refine ha (back n ω) (back n τ) fun i hi => ?_
  have h' := mem_range.mp hi
  rw [back_at n _ (by omega),back_at n _ (by omega)]
  exact he _ (mem_Ico.mpr (by omega))
end Erdos521
