module
public import F521.ConeMass
public import F521.ConeDefs
public import F521.Cylinder

@[expose] public section


open MeasureTheory Finset
noncomputable section
namespace Erdos521.Cone

def top (k a b : ℕ) : Set Signs :=
  {ω ∈ path k | (a:ℝ) ≤ u ω k ∧ (b:ℝ) ≤ v ω k}

lemma top_prefix (k a b : ℕ) (ω ω' : Signs) (h : ∀ i < 2*k, ω i = ω' i) :
    ω ∈ top k a b ↔ ω' ∈ top k a b := by
  have e (i : ℕ) (hi : i ≤ k) : u ω i = u ω' i ∧ v ω i = v ω' i := by
    constructor <;> apply sum_congr rfl <;> intro j hj <;>
      rw [h (2*j) (by have := mem_range.mp hj; omega),
        h (2*j+1) (by have := mem_range.mp hj; omega)]
  have ep : ω ∈ path k ↔ ω' ∈ path k := by
    change (∀ i ≤ k, _) ↔ (∀ i ≤ k, _)
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    rw [(e i hi).1, (e i hi).2]
  simp only [top, Set.mem_ofPred_eq, ep, (e k le_rfl).1, (e k le_rfl).2]

lemma top_meas (k a b : ℕ) : MeasurableSet (top k a b) :=
  measurable_prefix (2*k) _ (top_prefix k a b)

lemma top_path (k : ℕ) : top k 0 0 = path k := by
  ext ω
  exact ⟨fun h => h.1, fun h => ⟨h, by simpa using h k le_rfl⟩⟩

lemma down (a : ℕ) {z : ℝ} (hz : 0 ≤ z) : ((a:ℝ) ≤ z + 1 ↔ (↑(a-1 : ℕ):ℝ) ≤ z) := by
  cases a with
  | zero => simpa [hz] using show (0:ℝ) ≤ z+1 from by linarith
  | succ n => simp

def prev (x y : Bool) (a b : ℕ) : ℕ × ℕ :=
  match x, y with
  | true, true => (a-1,b)
  | true, false => (a,b-1)
  | false, true => (a,b+1)
  | false, false => (a+1,b)

lemma top_iff (k a b : ℕ) (ω : Signs) :
    ω ∈ top (k+1) a b ↔ ω ∈ path k ∧ (a:ℝ) ≤ u ω (k+1) ∧ (b:ℝ) ≤ v ω (k+1) := by
  refine ⟨fun h => ⟨fun i hi => h.1 i (by omega),h.2⟩,fun h => ⟨?_,h.2⟩⟩
  intro i hi
  rcases hi.eq_or_lt with rfl|hlt
  · exact ⟨(Nat.cast_nonneg _).trans h.2.1, (Nat.cast_nonneg _).trans h.2.2⟩
  · exact h.1 i (by omega)

lemma top_next (k a b : ℕ) (x y : Bool) (ω : Signs) (hx : ω (2*k) = x)
    (hy : ω (2*k+1) = y) :
    ω ∈ top (k+1) a b ↔ ω ∈ top k (prev x y a b).1 (prev x y a b).2 := by
  rw [top_iff]
  apply and_congr_right
  intro hk
  have hu : u ω (k+1) = u ω k + (sign x + sign y) / 2 := by
    simp [u,sum_range_succ,hx,hy]
  have hv : v ω (k+1) = v ω k + (sign x - sign y) / 2 := by
    simp [v,sum_range_succ,hx,hy]
  have hp := hk k le_rfl
  rw [hu,hv]
  cases x <;> cases y <;> norm_num [sign,prev] <;>
    simp [down a hp.1,down b hp.2]

lemma split_bit (A : Set Signs) (h : MeasurableSet A) (j : ℕ) :
    rademacherMeasure.real A = rademacherMeasure.real {ω ∈ A | ω j = true} + rademacherMeasure.real {ω ∈ A | ω j = false} := by
  have hf : MeasurableSet {ω ∈ A | ω j = false} := h.inter (coin_reads j false).meas
  rw [← measureReal_union (by
    rw [Set.disjoint_left]
    rintro ω ⟨_,ht⟩ ⟨_,he⟩
    simp_all) hf]
  congr 1
  ext ω
  cases he : ω j <;> simp [he]

lemma step_top (k a b : ℕ) :
    rademacherMeasure.real (top (k+1) a b) =
      rademacherMeasure.real (top k (a-1) b)/4 + rademacherMeasure.real (top k a (b-1))/4 +
      rademacherMeasure.real (top k a (b+1))/4 + rademacherMeasure.real (top k (a+1) b)/4 := by
  let A := top (k+1) a b
  have h (x y : Bool) :
      rademacherMeasure.real {ω ∈ {ω ∈ A | ω (2*k) = x} | ω (2*k+1) = y} =
      rademacherMeasure.real (top k (prev x y a b).1 (prev x y a b).2)/4 := by
    rw [← measure_pair k _ (top_prefix _ _ _) x y]
    congr 1
    ext ω
    exact ⟨fun ⟨⟨hω,hx⟩,hy⟩ => ⟨(top_next _ _ _ _ _ _ hx hy).mp hω,hx,hy⟩,
      fun ⟨hω,hx,hy⟩ => ⟨⟨(top_next _ _ _ _ _ _ hx hy).mpr hω,hx⟩,hy⟩⟩
  have hm : MeasurableSet A := top_meas _ _ _
  have hs (x : Bool) : MeasurableSet {ω ∈ A | ω (2*k) = x} := hm.inter (coin_reads _ x).meas
  rw [split_bit A hm (2*k), split_bit _ (hs true) (2*k+1), split_bit _ (hs false) (2*k+1),
    h, h, h, h, ← add_assoc]
  rfl

lemma exact_tail (k a b : ℕ) : rademacherMeasure.real (top k a b) = tail k a b := by
  induction k generalizing a b with
  | zero =>
    have h0 : path 0 = Set.univ := by ext ω; simp [path,u,v]
    have h1 : top 0 a b = if a=0 ∧ b=0 then Set.univ else ∅ := by
      ext ω
      simp [top,h0,u,v,Set.mem_ite_empty_right]
    rw [h1]
    have ha : (a:ℤ)+b=0 ↔ a=0 ∧ b=0 := by omega
    have hb : (a:ℤ)+1+b ≠ 0 := by omega
    have hc : (a:ℤ)+(b+1) ≠ 0 := by omega
    have hd : (a:ℤ)+1+(b+1) ≠ 0 := by omega
    by_cases h : a=0 ∧ b=0
    · simp [h.1,h.2,tail,point,p]
    · simp only [ite_eq_right h,tail,point,p,ha,hb,hc,hd]
      simp
  | succ k ih => rw [step_top, fold_tail, ih, ih, ih, ih]
end Erdos521.Cone
