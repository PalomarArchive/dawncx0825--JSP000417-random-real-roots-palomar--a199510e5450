module
public import F521.FourierDefs
public import F521.Cylinder

@[expose] public section


open MeasureTheory Finset Real
noncomputable section
namespace Erdos521.Words

abbrev Idx (k : ℕ) := ↥(range (k+2))
abbrev Word (k : ℕ) := Idx k → Bool
variable {k : ℕ}

def lift (f : Word k) : Signs := fun i => if h : i ∈ range (k+2) then f ⟨i,h⟩ else false

lemma lift_apply (f : Word k) (i : Idx k) : lift f i.val = f i := by
  simp [lift,i.property]

def block (s : Finset ℕ) (ω : Signs) := {τ : Signs | ∀ i ∈ s, τ i = ω i}

lemma block_reads (s : Finset ℕ) (ω : Signs) : Reads s (block s ω) := by
  intro τ τ' h
  exact ⟨fun he i hi => (h i hi).symm.trans (he i hi),
    fun he i hi => (h i hi).trans (he i hi)⟩

lemma block_mass (s : Finset ℕ) (ω : Signs) :
    rademacherMeasure.real (block s ω) = (1/2:ℝ)^s.card := by
  induction s using Finset.induction_on with
  | empty =>
    have he : block ∅ ω = Set.univ := by ext; simp [block]
    simp [he]
  | @insert j s hj ih =>
    have he : block (insert j s) ω = block s ω ∩ {τ | τ j = ω j} := by
      ext; simp [block, and_comm]
    rw [he, (block_reads s ω).product (coin_reads _ _) (by simp [hj]), ih, coin_mass,
      card_insert_of_notMem hj, pow_succ]

def which (k : ℕ) (w s : ℝ) (f : Word k) := W (lift f) k = w ∧ S (lift f) k = s
def weight (k : ℕ) := (1/2:ℝ)^(k+2)

open Classical in
lemma atoms (k : ℕ) (w s : ℝ) :
    rademacherMeasure.real {ω | W ω k = w ∧ S ω k = s} =
    ∑ f : Word k, if which k w s f then weight k else 0 := by
  let B := fun f : Word k => block (range (k+2)) (lift f)
  let I := univ.filter (which k w s)
  have co {ω τ : Signs} (h : ∀ i ∈ range (k+2), ω i = τ i) :
      W ω k = W τ k ∧ S ω k = S τ k := by
    constructor <;> apply sum_congr rfl <;> intro i hi <;> rw [h i hi]
  have hu : {ω | W ω k = w ∧ S ω k = s} = ⋃ f ∈ I, B f := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion,I,mem_filter,mem_univ,true_and]
    constructor
    · intro h
      let f : Word k := fun i => ω i.val
      have hb : ω ∈ B f := fun i hi => (lift_apply f ⟨i,hi⟩).symm
      obtain ⟨e,g⟩ := co hb
      exact ⟨f,⟨e.symm.trans h.1,g.symm.trans h.2⟩,hb⟩
    · rintro ⟨f, hf, hb⟩
      obtain ⟨e,g⟩ := co hb
      exact ⟨e.trans hf.1,g.trans hf.2⟩
  have hd : (I : Set (Word k)).PairwiseDisjoint B := by
    intro f _ g _ hfg
    rw [Function.onFun,Set.disjoint_left]
    intro ω hf hg
    apply hfg
    funext i
    rw [← lift_apply f i, ← lift_apply g i, ← hf i.val i.property, ← hg i.val i.property]
  rw [hu, measureReal_biUnion_finset hd (fun f _ => (block_reads _ _).meas)]
  simp only [B,I,block_mass,card_range,weight,sum_filter]

lemma gap (x y : Signs) (k : ℕ) (a : ℕ → ℕ) :
    ∃ z : ℤ, (∑ i ∈ range k, (a i : ℝ) * sign (x i)) -
      (∑ i ∈ range k, (a i : ℝ) * sign (y i)) = 2 * z := by
  let d (i : ℕ) : ℤ := if x i then (if y i then 0 else a i) else (if y i then -(a i:ℤ) else 0)
  refine ⟨∑ i ∈ range k, d i, ?_⟩
  rw [← sum_sub_distrib,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  cases hx : x i <;> cases hy : y i <;> simp [hx,hy,sign,d] <;> ring

lemma gapW (x y : Signs) (k : ℕ) : ∃ z : ℤ, W x k - W y k = 2*z :=
  gap x y (k+2) (fun i => k+1-i)
lemma gapS (x y : Signs) (k : ℕ) : ∃ z : ℤ, S x k - S y k = 2*z := by
  simpa [S] using gap x y (k+2) (fun _ => 1)

end Erdos521.Words
