module
public import F521.FourierAtoms

@[expose] public section

open MeasureTheory Finset Real
noncomputable section
namespace Erdos521.Words

variable {k : ℕ}

def spin (a x : ℝ) := Complex.exp ((a:ℂ) * Complex.I * (x:ℂ))

def wave (u v w s a b x y : ℝ) : ℂ :=
  (Real.exp (u*a+v*b):ℂ) * spin (a-w) x * spin (b-s) y

def packet (k : ℕ) (u v w s x y : ℝ) : ℂ :=
  ∑ f : Word k, (weight k:ℂ) * wave u v w s (W (lift f) k) (S (lift f) k) x y

def term (u v x y : ℝ) (i : ℕ) (b : Bool) : ℂ :=
  ((u:ℂ) + x*Complex.I) * i * sign b + ((v:ℂ) + y*Complex.I) * sign b

lemma osc_eq (u v x y : ℝ) (i : ℕ) :
    osc (u*i+v) (x*i+y) = ∑ b : Bool, 1/2 * Complex.exp (term u v x y i b) := by
  let z : ℂ := ↑(u*i+v) + ↑(x*i+y) * Complex.I
  have ht : term u v x y i true = z := by simp [term,sign,z]; ring
  have hf : term u v x y i false = -z := by simp [term,sign,z]; ring
  rw [Fintype.sum_bool,ht,hf]
  unfold osc
  change (Complex.exp z + Complex.exp (-z))/2 = _
  ring

lemma spectrum (f : Word k) (u v x y : ℝ) :
    ∑ i : Idx k, term u v x y (k+1-i.val) (f i) =
    ((u:ℂ) + x*Complex.I) * W (lift f) k + ((v:ℂ) + y*Complex.I) * S (lift f) k := by
  unfold W S
  rw [← sum_coe_sort (range (k+2)) (fun i => (((k+1-i:ℕ):ℝ) * sign (lift f i))), ← sum_coe_sort (range (k+2)) (fun i => sign (lift f i)),
    Complex.ofReal_sum,Complex.ofReal_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [lift_apply]
  simp only [term,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]

lemma packet_eq (k : ℕ) (u v w s x y : ℝ) :
    packet k u v w s x y =
      (∏ j ∈ range (k+2), osc (u*j+v) (x*j+y)) * spin (-w) x * spin (-s) y := by
  let T := fun (i : Idx k) (b : Bool) =>
    (1/2:ℂ) * Complex.exp (term u v x y (k+1-i.val) b)
  have hprod : (∏ j ∈ range (k+2), osc (u*j+v) (x*j+y)) = ∑ f : Word k, ∏ i, T i (f i) := by
    rw [← Fintype.prod_sum T, ← prod_range_reflect (fun j : ℕ => osc (u*j+v) (x*j+y)) (k+2),
      ← prod_coe_sort]
    apply prod_congr rfl
    intro i _
    exact osc_eq _ _ _ _ _
  rw [hprod, sum_mul, sum_mul]
  unfold packet
  apply sum_congr rfl
  intro f _
  simp only [T,prod_mul_distrib, prod_const,card_univ,Idx,Fintype.card_coe,card_range]
  rw [← Complex.exp_sum, spectrum]
  simp only [wave,spin,weight,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat,Complex.ofReal_exp, mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma spin_one (a x : ℝ) : ‖spin a x‖ = 1 := by simp [spin, Complex.norm_exp]

lemma packet_norm (k : ℕ) (u v w s x y : ℝ) :
    ‖packet k u v w s x y‖ = torus (k+2) u v x y := by
  simp [packet_eq,spin_one,norm_prod,torus]

end Erdos521.Words
