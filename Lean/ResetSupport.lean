module

public import ResetJensen

public section
namespace RTwo
namespace Mixing
open Thermal Symm Stats
variable {I X H : Type*} [Fintype I] [DecidableEq I] [Fintype X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P A ρ : Op H} {S : X → Type*} [∀ x, Fintype (S x)]
  {V : ∀ x, S x → Op H} {d : X → ℝ} {L : X → Op H}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

theorem squares_one (U : Op H) (v : H) : form (U*star U) v = ‖star U v‖^2 := by
  have h := dress_form 1 (star U) v
  rw [star_star,mul_one] at h
  rw [h]; exact real_inner_self_eq_norm_sq _

theorem kraus_range (k : Kraus V d L P) (sa : star P = P) (idp : P*P = P)
    (x : X) (s : S x) : P * V x s = V x s := by
  have annihilate (v : H) : star (V x s) ((1-P) v) = 0 := by
    let w := (1-P) v
    have h : P w = 0 := by
      change (P*(1-P)) v = 0; rw [mul_sub,mul_one,idp,sub_self]; rfl
    have total : (∑ a, ‖star (V x a) w‖^2) = 0 := by
      simp_rw [← squares_one,← linear_forms,k.2.2.2,form,h,inner_zero_right]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => sq_nonneg ‖star (V x a) w‖)).mp total s (Finset.mem_univ s)))
  have z : star (V x s)*(1-P) = 0 := by ext v; exact annihilate v
  have zz := congrArg star z
  rw [star_mul,star_sub,star_one,sa,star_star,star_zero,sub_mul,one_mul,sub_eq_zero] at zz
  exact zz.symm

theorem reset_range (k : Kraus V d L P) (sa : star P = P) (idp : P*P = P) (ρ : Op H) :
    P * reset V d ρ = reset V d ρ ∧ reset V d ρ * P = reset V d ρ := by
  have right (x : X) (s : S x) : star (V x s)*P = star (V x s) := by
    have h := congrArg star (kraus_range k sa idp x s); rwa [star_mul,sa] at h
  constructor
  · simp only [reset,branch_eval,Finset.mul_sum,mul_smul_comm,← mul_assoc,kraus_range k sa idp]
  · simp only [reset,branch_eval,Finset.sum_mul,smul_mul_assoc,mul_assoc,right]

variable [FiniteDimensional ℂ H]

theorem atom_form (b : OrthonormalBasis I ℂ H) (i : I) (A : Op H) : atom b i A = form A (b i) := by
  rw [atom_eq,tr_coord b,map_mul,coord_line,Matrix.trace]
  simp only [Matrix.diag_apply,Matrix.mul_diagonal,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Stats.entry,form,real_inner_eq_re_inner ℂ]; rfl

omit [FiniteDimensional ℂ H] in
theorem corner_mean (k : Kraus V d L P) (sa : star P = P) (idp : P*P = P) (A ρ : Op H) :
    tr (reset V d ρ * (P*A*P)) = tr (reset V d ρ * A) := by
  obtain ⟨l,r⟩ := reset_range k sa idp ρ
  rw [← mul_assoc,← mul_assoc,r,cycle _ P,← mul_assoc,l]

#print axioms kraus_range
#print axioms reset_range
#print axioms atom_form
end Mixing
end RTwo
