module
public import F521.Endpoint
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
namespace Erdos521

def Reads (I : Finset ℕ) (A : Set Signs) :=
  ∀ ω ω' : Signs, (∀ i ∈ I, ω i = ω' i) → (ω ∈ A ↔ ω' ∈ A)

abbrev project (I : Finset ℕ) (ω : Signs) (i : I) := ω i

theorem Reads.encode {I : Finset ℕ} {A : Set Signs} (h : Reads I A) :
    ∃ s : Set (I → Bool), MeasurableSet s ∧ A = project I ⁻¹' s := by
  refine ⟨project I '' A, (Set.toFinite _).measurableSet, ?_⟩
  ext ω
  exact ⟨fun hw => ⟨ω,hw,rfl⟩, fun ⟨v,hv,e⟩ =>
    (h v ω (fun i hi => congrFun e ⟨i,hi⟩)).mp hv⟩

theorem Reads.meas {I : Finset ℕ} {A : Set Signs} (h : Reads I A) :
    MeasurableSet A := by
  obtain ⟨s,hs,e⟩ := h.encode
  rw [e]
  exact hs.preimage (Measurable.of_eval fun i => measurable_pi_apply (i : ℕ))

theorem measurable_prefix (k : ℕ) (A : Set Signs)
    (h : ∀ ω ω' : Signs, (∀ i < k, ω i = ω' i) → (ω ∈ A ↔ ω' ∈ A)) : MeasurableSet A :=
  Reads.meas (I := range k) fun u v he => h u v fun i hi => he i (mem_range.mpr hi)

theorem coins_indep : iIndepFun (fun (i : ℕ) (ω : Signs) => ω i) rademacherMeasure := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
  unfold rademacherMeasure
  simp only [Measure.map_id',Measure.infinitePi_map_eval]

theorem Reads.product {I J : Finset ℕ} {A B : Set Signs} (ha : Reads I A) (hb : Reads J B)
    (hd : Disjoint I J) :
    rademacherMeasure.real (A ∩ B) = rademacherMeasure.real A * rademacherMeasure.real B := by
  obtain ⟨s,hs,es⟩ := ha.encode
  obtain ⟨t,ht,et⟩ := hb.encode
  rw [es,et]
  have h := coins_indep.indepFun_finset I J hd (fun i => measurable_pi_apply i)
  exact (congrArg ENNReal.toReal (h.measure_inter_preimage_eq_mul s t hs ht)).trans
    ENNReal.toReal_mul

theorem coin_mass (i : ℕ) (x : Bool) :
    rademacherMeasure.real {ω | ω i = x} = 1/2 := by
  change (rademacherMeasure ((fun ω : Signs => ω i) ⁻¹' {x})).toReal = _
  rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _)]
  unfold rademacherMeasure
  rw [Measure.infinitePi_map_eval]
  cases x <;> norm_num [fairCoin,Measure.dirac_apply]

theorem coin_reads (i : ℕ) (x : Bool) : Reads {i} {ω | ω i = x} := by
  intro u v he
  simp [he i (by simp)]

theorem measure_pair (k : ℕ) (A : Set Signs)
    (h : ∀ ω ω' : Signs, (∀ i < 2*k, ω i = ω' i) → (ω ∈ A ↔ ω' ∈ A)) (x y : Bool) :
    rademacherMeasure.real {ω ∈ A | ω (2*k) = x ∧ ω (2*k+1) = y} =
      rademacherMeasure.real A / 4 := by
  have hr : Reads (range (2*k)) A :=
    fun u v he => h u v fun i hi => he i (mem_range.mpr hi)
  have hp : Reads {2*k,2*k+1} ({ω | ω (2*k) = x} ∩ {ω | ω (2*k+1) = y}) := by
    intro u v he
    simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,he (2*k) (by simp),he (2*k+1) (by simp)]
  change rademacherMeasure.real (A ∩ ({ω | ω (2*k) = x} ∩ {ω | ω (2*k+1) = y})) = _
  rw [hr.product hp (by simp), (coin_reads _ _).product (coin_reads _ _) (by simp),
    coin_mass, coin_mass]
  ring
end Erdos521
