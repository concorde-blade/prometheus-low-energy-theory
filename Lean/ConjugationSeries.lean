module

public import StagePrices

public section
namespace RTwo
open NormedSpace
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

@[expose] noncomputable def adCL (S : A) : A →L[ℝ] A :=
  ContinuousLinearMap.mul ℝ A S - (ContinuousLinearMap.mul ℝ A).flip S

@[expose] def nestedAd (S B : A) : ℕ → A
  | 0 => B
  | n+1 => bracket S (nestedAd S B n)

theorem ad_power (S B : A) (n : ℕ) : (adCL S ^ n) B = nestedAd S B n := by
  induction n with
  | zero => rw [pow_zero,nestedAd]; rfl
  | succ n ih =>
    rw [pow_succ',nestedAd]
    change bracket S ((adCL S ^ n) B) = _; rw [ih]

theorem ad_scale (S : A) (s : ℝ) : adCL (s • S) = s • adCL S := by
  ext x; change bracket (s • S) x = s • bracket S x
  rw [bracket,bracket,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem scaled_power (S B : A) (s : ℝ) (n : ℕ) : ((s • adCL S)^n) B = s^n • nestedAd S B n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_smul,nestedAd]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',nestedAd]
    change s • adCL S (((s • adCL S)^n) B) = _
    rw [ih,map_smul,smul_smul]; rfl

variable [CompleteSpace A]

theorem ad_evolution (S B : A) (t : ℝ) : HasDerivAt (fun u : ℝ => exp (u • adCL S) B)
    (bracket (exp (t • adCL S) B) (-S)) t := by
  have d := (hasDerivAt_exp_smul_const' (adCL S) t).clm_apply (hasDerivAt_const t B)
  rw [map_zero,add_zero] at d
  have eq : bracket (exp (t • adCL S) B) (-S) = (adCL S * exp (t • adCL S)) B := by
    change bracket _ _ = bracket S (exp (t • adCL S) B)
    rw [bracket,bracket,neg_mul,mul_neg,neg_sub_neg]
  rw [eq]; exact d

variable [StarRing A] [CStarRing A] [Nontrivial A] [StarModule ℝ A] {S : A}

theorem ad_exponential (skew : star S = -S) (B : A) :
    exp (adCL S) B = exp S * B * star (exp S) := by
  have h := compare_path (C:=-S) (L:=0) (by rw [star_neg,skew]) (ad_evolution S B)
    zero_le_one (by intro s _; rw [sub_self,norm_zero])
  have eq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (h.trans_eq (mul_one _)) (norm_nonneg _)))
  have z : (0:ℝ) • adCL S = 0 := by ext x; exact zero_smul ℝ _
  rw [evolve,neg_neg,one_smul,one_smul,one_smul,z,exp_zero] at eq
  rw [star_exp,skew]; exact eq

/-- The series is an exact fixed-volume identity for every real s. It
makes no volume-uniform claim about the norm of the total Hamiltonian. -/
theorem conjugation_series (skew : star S = -S) (B : A) (s : ℝ) :
    HasSum (fun n : ℕ => (s^n/(n.factorial:ℝ)) • nestedAd S B n)
      (exp (s • S)*B*star (exp (s • S))) := by
  have sk : star (s • S) = -(s • S) := by rw [star_smul,skew,star_trivial,smul_neg]
  rw [← ad_exponential sk,ad_scale]
  have h := (ContinuousLinearMap.apply ℝ A B).hasSum (exp_series_hasSum_exp' (𝕂:=ℝ) (s • adCL S))
  have eq (n : ℕ) : (s^n/(n.factorial:ℝ)) • nestedAd S B n =
      ContinuousLinearMap.apply ℝ A B (((n.factorial:ℝ)⁻¹) • (s • adCL S)^n) := by
    change _ = (n.factorial:ℝ)⁻¹ • ((s • adCL S)^n) B
    rw [scaled_power,smul_smul,div_eq_mul_inv,mul_comm]
  simp_rw [eq]; exact h

omit [Nontrivial A] in
theorem derivative_first (skew : star S = -S) (B F : A) :
    HasDerivAt (fun s : ℝ => exp (s • S) * (B + s • F) * star (exp (s • S)))
      (F + bracket S B) 0 := by
  have h := moving_deriv (-S) ((hasDerivAt_const (0:ℝ) B).add ((hasDerivAt_id' (0:ℝ)).smul_const F))
  have eq (s : ℝ) : star (exp (s • S)) = exp (s • (-S)) := by rw [star_exp,star_smul,star_trivial,skew]
  simp_rw [eq]
  simpa only [Pi.add_apply,evolve,neg_neg,one_smul,zero_add,zero_smul,add_zero,exp_zero,one_mul,mul_one,
    bracket,mul_neg,neg_mul,neg_sub_neg] using h

#print axioms ad_exponential
#print axioms conjugation_series
#print axioms derivative_first
end RTwo
