module

public import ConjMass

public section
namespace RTwo
namespace Symm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {I J : Type*} [Fintype I] [Fintype J]
  (b : OrthonormalBasis I ℂ H) (a : Module.Basis J ℂ (Op H))

@[expose] noncomputable def mass (R : Super H) := ∑ j, hs b (R (a j))

omit [CompleteSpace H] in
theorem mass_nonneg (R : Super H) : 0 ≤ mass b a R :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [CompleteSpace H] in
theorem mass_cont : Continuous (mass b a) := by
  apply continuous_finsetSum; intro j _; apply continuous_finsetSum; intro i _
  exact (((continuous_id.clm_apply continuous_const).clm_apply continuous_const).norm).pow 2

omit [CompleteSpace H] in
theorem mass_zero {R : Super H} (h : mass b a R = 0) : R = 0 := by
  have nz (j : J) : 0 ≤ hs b (R (a j)) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have eq := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nz j)).mp h
  have e : R.toLinearMap = 0 := a.ext fun j => hs_zero b (eq j (Finset.mem_univ _))
  apply ContinuousLinearMap.ext; intro v; exact LinearMap.congr_fun e v

omit [CompleteSpace H] in
theorem mass_mix (R T : Super H) :
    4 * mass b a (mix R T) + mass b a (R-T) = 2 * (mass b a R + mass b a T) := by
  simp only [mass,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _; exact hs_mix b (R (a j)) (T (a j))

theorem mass_invariant {S : Op H} (hu : S ∈ unitary (Op H)) (R : Super H) :
    mass b a ((adjointAction S).comp R) = mass b a R := by
  apply Finset.sum_congr rfl; intro j _; exact hs_invariant b hu _

omit [CompleteSpace H] in
theorem strict_minimum {R T : Super H} (same : mass b a T = mass b a R)
    (opt : mass b a R ≤ mass b a (mix R T)) : R = T := by
  apply sub_eq_zero.mp; apply mass_zero b a
  linarith only [mass_mix b a R T,same,opt,mass_nonneg b a (R-T)]

theorem mix_bound {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (x y : A) :
    ‖mix x y‖ ≤ (‖x‖ + ‖y‖)/2 := by
  rw [mix,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [norm_add_le x y]

theorem adjoint_bound [Nontrivial H] {S : Op H} (hu : S ∈ unitary (Op H)) (x : Op H) :
    ‖adjointAction S x‖ ≤ ‖x‖ := by
  rw [adjointAction_apply]
  apply (norm_mul_le _ _).trans
  have hs : star S ∈ unitary (Op H) := ⟨by rw [star_star,hu.2],by rw [star_star,hu.1]⟩
  rw [CStarRing.norm_of_mem_unitary hs,mul_one]
  exact (norm_mul_le _ _).trans_eq (by rw [CStarRing.norm_of_mem_unitary hu,one_mul])

#print axioms mass_invariant
#print axioms strict_minimum
end Symm
end RTwo
