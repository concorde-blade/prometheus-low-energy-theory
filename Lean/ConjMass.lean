module

public import SpinForms

public section
namespace RTwo
namespace Symm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {I J : Type*} [Fintype I] [Fintype J]

abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H
abbrev Super (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := Op H →L[ℂ] Op H

@[expose] noncomputable def mix {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (x y : A) :=
  (1/2:ℝ) • (x + y)

@[expose] noncomputable def adjointAction (S : Op H) : Super H :=
  (((ContinuousLinearMap.mul ℂ (Op H)).flip) (star S)).comp (ContinuousLinearMap.mul ℂ (Op H) S)

theorem adjointAction_apply (S X : Op H) : adjointAction S X = S*X*star S := rfl

omit [CompleteSpace H] in
theorem mix_apply (R T : Super H) (X : Op H) : mix R T X = mix (R X) (T X) := rfl

omit [CompleteSpace H] in
theorem mix_vec (X Y : Op H) (x : H) : mix X Y x = mix (X x) (Y x) := rfl

omit [CompleteSpace H] in
theorem mix_quad (x y : H) : 4 * ‖mix x y‖^2 + ‖x-y‖^2 = 2 * (‖x‖^2 + ‖y‖^2) := by
  rw [mix,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [parallelogram_law_with_norm ℂ x y]

variable (b : OrthonormalBasis I ℂ H)

@[expose] noncomputable def hs (X : Op H) := ∑ i, ‖X (b i)‖ ^ 2

theorem hs_star (X : Op H) : hs b (star X) = hs b X := by
  unfold hs
  calc
    _ = ∑ i, ∑ j, ‖inner ℂ (star X (b i)) (b j)‖ ^ 2 := by simp only [b.sum_sq_norm_inner_left]
    _ = ∑ j, ∑ i, ‖inner ℂ (b i) (X (b j))‖ ^ 2 := by
      rw [Finset.sum_comm]; simp only [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
    _ = _ := by simp only [b.sum_sq_norm_inner_right]

theorem hs_left {S : Op H} (hu : S ∈ unitary (Op H)) (X : Op H) : hs b (S*X) = hs b X := by
  apply Finset.sum_congr rfl; intro i _
  exact congrArg (· ^ 2) (unitary_norm hu.1 (X (b i)))

theorem hs_invariant {S : Op H} (hu : S ∈ unitary (Op H)) (X : Op H) :
    hs b (adjointAction S X) = hs b X := by
  rw [adjointAction_apply,mul_assoc,hs_left b hu,← hs_star b (X * star S),star_mul,star_star,
    hs_left b hu,hs_star]

omit [CompleteSpace H] in
theorem hs_mix (X Y : Op H) : 4 * hs b (mix X Y) + hs b (X-Y) = 2 * (hs b X + hs b Y) := by
  simp only [hs,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; exact mix_quad (X (b i)) (Y (b i))

omit [CompleteSpace H] in
theorem hs_zero {X : Op H} (h : hs b X = 0) : X = 0 := by
  have e := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖X (b i)‖)).mp h
  have a : X.toLinearMap = 0 := b.toBasis.ext fun i => norm_eq_zero.mp (sq_eq_zero_iff.mp (e i (Finset.mem_univ _)))
  ext v; exact LinearMap.congr_fun a v

#print axioms hs_invariant
#print axioms hs_mix
#print axioms hs_zero
end Symm
end RTwo
