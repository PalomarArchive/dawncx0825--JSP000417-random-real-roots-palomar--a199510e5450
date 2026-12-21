module
public import F521.Transform

@[expose] public section


/-! Orienting the top four coefficients gives a deterministic buffer, avoiding
any integrated positivity check at the upper end of a polynomial. -/
open Finset
namespace Erdos521
def deg (k : ℕ) := 2*k+3

theorem block_succ (ω : Signs) (k : ℕ) : block ω (k+1) = block ω k + digits ω k :=
  sum_range_succ _ _

theorem block_congr {ω τ : Signs} {m : ℕ} (h : ∀ i < m, ω i = τ i) :
    block ω m = block τ m :=
  sum_congr rfl fun i hi => by rw [digits, digits, h _ (mem_range.mp hi)]

theorem prefix_le (ω : Signs) (i : ℕ) : -1 ≤ digits ω i := by
  unfold digits
  cases ω i <;> norm_num [sign]

def mate (ω : Signs) (i : ℕ) := if i % 2 = 0 then ω i else !ω i

theorem back_alt (k i : ℕ) (ω : Signs) (hi : i ≤ deg k) :
    back (deg k) (alt ω) i = mate (back (deg k) ω) i := by
  rw [mate,back_at _ _ hi,back_at _ _ hi,alt]
  split <;> split <;> first | rfl | unfold deg at *; omega

theorem twice_block {ω : Signs} (h : ω ∈ start) (i : ℕ) :
    block ω (2*i+4) = 2 + 2 * Cone.u (skip ω) i ∧
    block (mate ω) (2*i+4) = 2 + 2 * Cone.v (skip ω) i := by
  induction i with
  | zero =>
    rcases h with ⟨a,b,c,d⟩
    norm_num [Cone.u,Cone.v,block,sum_range_succ,mate,digits,a,b,c,d,sign]
  | succ i ih =>
    rw [show 2*(i+1)+4 = 2*i+4+1+1 by omega,block_succ,block_succ,
      block_succ (mate ω),block_succ (mate ω),ih.1,ih.2]
    simp only [Cone.u, Cone.v, sum_range_succ, skip,digits,mate,
      show (2*i+4)%2 = 0 by omega, show (2*i+4+1)%2 = 1 by omega,
      show 2*i+1+4 = 2*i+4+1 by omega, ↓reduceIte, Nat.one_ne_zero]
    have sn (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]
    rw [sn]
    constructor <;> ring

theorem top_control {ω : Signs} {k m : ℕ} (he : ω ∈ anchor (ends k m)) :
    (∀ l ≤ deg k + 1, 0 ≤ block ω l ∧ 0 ≤ block (mate ω) l) ∧
    (2 * (m:ℝ) + 2 ≤ block ω (deg k + 1) ∧
     2 * (m:ℝ) + 2 ≤ block (mate ω) (deg k + 1)) := by
  rcases he with ⟨h, he⟩
  obtain ⟨hp,hu,hv⟩ := (ends_iff k m (skip ω)).mp he
  constructor
  · intro l hl
    by_cases small : l < 4
    · rcases h with ⟨a,b,c,d⟩
      interval_cases l <;> norm_num [block,sum_range_succ,mate,digits,a,b,c,sign]
    · let j := (l-4)/2
      have hj : j ≤ k := by unfold deg at hl; unfold j; omega
      have hh := hp j hj
      have eq := twice_block h j
      have dis : l = 2*j+4 ∨ l = 2*j+4+1 := by unfold j; omega
      rcases dis with dl|dl
      · rw [dl,eq.1,eq.2]; constructor <;> linarith
      · rw [dl,block_succ,block_succ (mate ω),eq.1,eq.2]
        constructor <;> linarith [prefix_le ω (2*j+4),prefix_le (mate ω) (2*j+4)]
  · have eq := twice_block h k
    rw [show deg k + 1 = 2*k+4 by rfl,eq.1,eq.2]
    constructor <;> linarith

def short (t m : ℕ) : Set Signs := {ω | ∃ i ≤ t, 2 * (m:ℝ) + 1 ≤ block ω i}

def cut (k m t : ℕ) := back (deg k) ⁻¹' anchor (ends k m) \
   ((back (deg k) ⁻¹' short t m) ∪ ((back (deg k) ∘ alt) ⁻¹' short t m))

theorem one_admissible {ω : Signs} {n m t : ℕ} (ht : t ≤ n)
    (hs : ∀ i ≤ n+1, 0 ≤ block (back n ω) i)
    (hb : 2 * (m:ℝ)+2 ≤ block (back n ω) (n+1))
    (hh : back n ω ∉ short t m) :
    Admissible ω n (n-t) := by
  have rev (l : ℕ) (hl : l ≤ n+1) :
      block (back n ω) l = ∑ i ∈ range l, digits ω (n-i) :=
    sum_congr rfl (fun i hi => by
      have := mem_range.mp hi
      rw [digits,digits,back_at _ _ (by omega)])
  constructor
  · intro i hi hn
    have hh' : block (back n ω) (n-i) < 2 * (m:ℝ) + 1 :=
      lt_of_not_ge (fun he => hh ⟨n-i,by omega,he⟩)
    rw [rev _ (by omega),← Nat.Ico_zero_eq_range,sum_Ico_reflect _ _ (show n-i ≤ n+1 by omega),
      show n+1-(n-i) = i+1 by omega,Nat.sub_zero] at hh'
    rw [rev _ le_rfl, ← Nat.Ico_zero_eq_range,sum_Ico_reflect _ _ le_rfl,
      Nat.sub_self,Nat.sub_zero,← sum_Ico_consecutive _ (show 0 ≤ i+1 by omega)
        (show i+1 ≤ n+1 by omega),Nat.Ico_zero_eq_range] at hb
    unfold block
    linarith
  · intro i hi
    rw [← rev i hi]; exact hs i hi

theorem adm_both {ω : Signs} {k m t : ℕ} (ht : t ≤ deg k) (h : ω ∈ cut k m t) :
    Admissible ω (deg k) (deg k-t) ∧ Admissible (alt ω) (deg k) (deg k-t) := by
  rcases h with ⟨h,h'⟩
  obtain ⟨hp, hu,hv⟩ := top_control (ω := back (deg k) ω) (k:=k) (m:=m) h
  have e (i : ℕ) (hi : i ≤ deg k + 1) :
      block (back (deg k) (alt ω)) i = block (mate (back (deg k) ω)) i :=
    block_congr fun j hj => back_alt k j ω (by omega)
  exact ⟨one_admissible ht (fun i hi => (hp i hi).1) hu (fun ha => h' (.inl ha)),
    one_admissible ht (fun i hi => (e i hi).symm ▸ (hp i hi).2)
      ((e _ le_rfl).symm ▸ hv) (fun ha => h' (.inr ha))⟩
end Erdos521
