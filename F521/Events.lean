module
public import F521.Deviation
public import F521.Cone
public import F521.Criterion

@[expose] public section

open MeasureTheory Filter Finset
namespace Erdos521
noncomputable section

theorem crossing_read (j : ℕ) : Reads (range (j+2)) (crossing j) := by
  intro ω τ h
  have hw : W ω j = W τ j := sum_congr rfl fun i hi => by rw [h _ hi]
  have hs : S ω j = S τ j := sum_congr rfl fun i hi => by rw [h _ hi]
  simp [crossing,hw,hs]

theorem Reads.alt {j : ℕ} {A : Set Signs} (h : Reads (range j) A) :
    Reads (range j) (Erdos521.alt ⁻¹' A) := by
  intro ω τ he
  exact h _ _ fun i hi => by simp [Erdos521.alt,he _ hi]

def broad (k l : ℕ) := back (deg k) ⁻¹' anchor (Cone.path l)

theorem broad_read {k l : ℕ} (h : l ≤ k) :
    Reads (Ico (deg k + 1 - (2*l+4)) (deg k+1)) (broad k l) :=
  back_read (by unfold deg; omega) (anchor_read (read_path l))

theorem broad_probability (k l : ℕ) :
    rademacherMeasure.real (broad k l) = 1/16 * rademacherMeasure.real (Cone.path l) :=
  ((back_law _).measureReal_preimage (anchor_read (read_path l)).meas.nullMeasurableSet).trans
    (anchor_mass (read_path l))

theorem broad_contains {k l m t : ℕ} (h : l ≤ k) : cut k m t ⊆ broad k l := by
  intro ω e
  exact ⟨e.1.1,fun j hj => e.1.2.1 j (hj.trans h)⟩

theorem cut_meas (k m t : ℕ) : MeasurableSet (cut k m t) :=
  ((anchor_read (read_ends k m)).meas.preimage (back_law _).measurable).diff
    (((short_read t m).meas.preimage (back_law _).measurable).union
      ((short_read t m).meas.preimage ((back_law _).comp alt_law).measurable))

theorem cut_reads {k m t : ℕ} (h : t ≤ deg k) : Reads (range (deg k+1)) (cut k m t) := by
  intro ω τ e
  have eq (i : ℕ) (hi : i ≤ deg k) : back (deg k) ω i = back (deg k) τ i := by
    rw [back_at _ _ hi,back_at _ _ hi];exact e _ (mem_range.mpr (by omega))
  have ea (i : ℕ) (hi : i < t) : back (deg k) (alt ω) i = back (deg k) (alt τ) i := by
    rw [back_alt _ _ _ (by omega),back_alt _ _ _ (by omega),mate,mate,eq _ (by omega)]
  refine and_congr ?_ (not_congr (or_congr ?_ ?_))
  · apply anchor_read (read_ends k m)
    intro i hi
    have := mem_range.mp hi; exact eq i (by unfold deg; omega)
  · exact short_read t m _ _ fun i hi => eq i ((mem_range.mp hi).le.trans h)
  · exact short_read t m _ _ fun i hi => ea i (mem_range.mp hi)

def spent (p : ℕ) (ω : Signs) : ℝ :=
  (∑ j ∈ range p, (crossing j).indicator 1 ω) +
  (∑ j ∈ range p, (alt ⁻¹' crossing j).indicator 1 ω)

def budget (k : ℕ) := (63/100 : ℝ) * Real.log (deg k)

def good (k m t : ℕ) := {ω ∈ cut k m t | spent (deg k - t) ω < budget k}

theorem good_reads {k m t : ℕ} (h : t ≤ deg k) : Reads (range (deg k+1)) (good k m t) := by
  intro ω τ e
  apply and_congr (cut_reads h ω τ e)
  have eq (j) (hj : j ∈ range (deg k - t)) {A : Set Signs} (ha : Reads (range (j+2)) A) :
      A.indicator (1 : Signs → ℝ) ω = A.indicator 1 τ := by
    classical
    have hmem := ha ω τ fun i hi => e _ (mem_range.mpr (by
      have := mem_range.mp hj
      have := mem_range.mp hi
      omega))
    simp only [Set.indicator_apply,hmem, Pi.one_apply]
  have h1 := sum_congr (s₁ := range (deg k - t)) rfl
    (fun j hj => eq j hj (crossing_read j))
  have h2 := sum_congr (s₁ := range (deg k - t)) rfl
    (fun j hj => eq j hj (crossing_read j).alt)
  unfold spent
  rw [h1,h2]

theorem good_few {k m t : ℕ} (h : t ≤ deg k) (ω : Signs) (hω : ω ∈ good k m t) :
    Sparse ω (2*k+3) := by
  obtain ⟨hcut,hsp⟩ := hω
  obtain ⟨ha,hb⟩ := adm_both h hcut
  have hroot := bound_total (Nat.sub_le (deg k) t) ha hb
  change (total ω (deg k) : ℝ) < budget k + 2
  refine hroot.trans_lt (add_lt_add_left ?_ _)
  classical
  simpa [spent,Set.indicator_apply] using hsp

theorem broad_indep {k l i m t : ℕ} {A : Set Signs}
    (h : i+2*l ≤ 2*k) (ha : Reads (range i) A) :
    rademacherMeasure.real (cut k m t ∩ A) ≤
      (1/16 * rademacherMeasure.real (Cone.path l))*rademacherMeasure.real A := by
  have hl : l ≤ k := by omega
  apply (measureReal_mono (Set.inter_subset_inter_left A
    (broad_contains (m:=m) (t:=t) hl))).trans
  have hd : Disjoint (Ico (deg k+1-(2*l+4)) (deg k+1)) (range i) := by
    rw [disjoint_left]
    intro x hx hy
    have := (mem_Ico.mp hx).1
    have := mem_range.mp hy
    unfold deg at *; omega
  rw [(broad_read hl).product ha hd,broad_probability]

theorem good_pairs {i j m t m' t' : ℕ} (h : t ≤ deg i) (hij : i ≤ j) :
    rademacherMeasure.real (good i m t ∩ good j m' t') ≤
      4 / (((i:ℝ)+1)*((↑(j-i):ℝ)+1)) := by
  have hi : rademacherMeasure.real (good i m t) ≤ 1/16 * (2/((i:ℝ)+1)) := by
    have hs : good i m t ⊆ broad i i := fun _ hx => broad_contains le_rfl hx.1
    apply (measureReal_mono hs).trans
    rw [broad_probability]
    gcongr
    exact Cone.crude i
  let l := j-i-2
  have hl : ((j-i:ℕ) : ℝ)+1 ≤ 3*((l:ℝ)+1) := by
    exact_mod_cast (show j-i+1 ≤ 3*(l+1) by unfold l; omega)
  by_cases he : i+2 ≤ j
  · have hs : good i m t ∩ good j m' t' ⊆ cut j m' t' ∩ good i m t :=
      fun _ hx => ⟨hx.2.1,hx.1⟩
    apply (measureReal_mono hs).trans
    apply (broad_indep (l:=l) (by unfold deg l; omega) (good_reads h)).trans
    calc
      _ ≤ 1/16 * (2/((l:ℝ)+1)) * (1/16 * (2/((i:ℝ)+1))) := by
        gcongr
        exact Cone.crude l
      _ ≤ _ := by field_simp; nlinarith [(Nat.cast_nonneg (α:=ℝ) l)]
  · apply (measureReal_mono Set.inter_subset_left).trans
    apply hi.trans
    have h' : ((j-i:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show j-i ≤ 1 by omega)
    field_simp
    linarith
end
end Erdos521
