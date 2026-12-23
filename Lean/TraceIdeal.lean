module

public import SpinDrives

public section
namespace RTwo
namespace Stats
open Symm
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {X Y U Z : Op H}

@[expose] noncomputable def testMap : Op H →ₗ[ℂ] Op H →L[ℂ] ℂ where
  toFun := tests
  map_add' A B := by ext W : 1; exact (congrArg tr (add_mul A B W)).trans (map_add tr _ _)
  map_smul' a A := by ext W : 1; exact (congrArg tr (smul_mul_assoc a A W)).trans (map_smul tr _ _)

omit [CompleteSpace H] in
theorem norm_continuous : Continuous (traceNorm (H:=H)) := by
  change Continuous (fun X : Op H => ‖testMap X‖)
  apply Continuous.norm (f:=fun X : Op H => testMap X)
  exact (testMap (H:=H)).continuous_of_finiteDimensional

omit [CompleteSpace H] in
theorem norm_sum (s : Finset I) (x : I → Op H) : traceNorm (∑ i ∈ s, x i) ≤ ∑ i ∈ s, traceNorm (x i) := by
  change ‖testMap (∑ i ∈ s, x i)‖ ≤ _
  rw [map_sum]; exact norm_sum_le s (fun i => testMap (x i))

omit [CompleteSpace H] in
theorem norm_add (X Y : Op H) : traceNorm (X+Y) ≤ traceNorm X + traceNorm Y := by
  change ‖testMap (X+Y)‖ ≤ _; rw [map_add]; exact norm_add_le (testMap X) (testMap Y)

omit [CompleteSpace H] in
theorem norm_scalar (t : ℂ) (X : Op H) : traceNorm (t • X) = ‖t‖ * traceNorm X := by
  have f (z : ℂ) (Y : Op H) : traceNorm (z • Y) ≤ ‖z‖ * traceNorm Y := by
    apply testing (mul_nonneg (norm_nonneg _) (norm_nn _)); intro V hv
    rw [smul_mul_assoc,map_smul,smul_eq_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (test_unit Y hv) (norm_nonneg _)
  apply le_antisymm (f t X)
  by_cases ht : t = 0
  · rw [ht,norm_zero,zero_mul]; exact norm_nn _
  have g := mul_le_mul_of_nonneg_left (f t⁻¹ (t • X)) (norm_nonneg t)
  rwa [inv_smul_smul₀ ht,norm_inv,← mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr ht),one_mul] at g

omit [CompleteSpace H] in
theorem norm_real (t : ℝ) (X : Op H) : traceNorm (t • X) = |t| * traceNorm X := by
  rw [← Complex.coe_smul t X,norm_scalar,Complex.norm_real,Real.norm_eq_abs]

omit [CompleteSpace H] in
theorem norm_mix (X Y : Op H) : traceNorm (mix X Y) ≤ (traceNorm X+traceNorm Y)/2 := by
  rw [mix,norm_real,abs_of_nonneg (by norm_num)]; linarith only [norm_add X Y]

omit [CompleteSpace H] in
theorem norm_left (Y X : Op H) : traceNorm (Y*X) ≤ ‖Y‖ * traceNorm X := by
  apply testing (mul_nonneg (norm_nonneg _) (norm_nn _)); intro Z hz
  rw [mul_assoc,cycle, mul_assoc,mul_comm ‖Y‖]
  exact (trace_test X _).trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hz)) (norm_nn _))

omit [CompleteSpace H] in
theorem norm_right (X Y : Op H) : traceNorm (X*Y) ≤ traceNorm X * ‖Y‖ := by
  apply testing (mul_nonneg (norm_nn _) (norm_nonneg _)); intro Z hz
  rw [mul_assoc]
  exact (trace_test X _).trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hz)) (norm_nn _))

theorem norm_adjoint_le (X : Op H) : traceNorm (star X) ≤ traceNorm X := by
  apply testing (norm_nn _); intro Z hz
  rw [← norm_star,← tr_star,star_mul,star_star,cycle]
  exact test_unit X ((norm_star Z).le.trans hz)

theorem norm_adjoint (X : Op H) : traceNorm (star X) = traceNorm X := by
  exact le_antisymm (norm_adjoint_le _) (by simpa only [star_star] using norm_adjoint_le (star X))

theorem unitaries_le (u : U ∈ unitary (Op H)) (v : Z ∈ unitary (Op H)) (X : Op H) :
    traceNorm (U*X*Z) ≤ traceNorm X := by
  have a : ‖U‖ ≤ 1 := by apply complementary_norm (Y:=0); rw [u.1,mul_zero,add_zero]
  have b : ‖Z‖ ≤ 1 := by apply complementary_norm (Y:=0); rw [v.1,mul_zero,add_zero]
  exact ((norm_right _ _).trans (mul_le_of_le_one_right (norm_nn _) b)).trans
    ((norm_left _ _).trans (mul_le_of_le_one_left (norm_nn _) a))

omit [FiniteDimensional ℂ H] in
theorem unit_star (u : U ∈ unitary (Op H)) : star U ∈ unitary (Op H) := by
  constructor <;> rw [star_star]; exact u.2; exact u.1

theorem norm_unitaries (u : U ∈ unitary (Op H)) (v : Z ∈ unitary (Op H)) (X : Op H) :
    traceNorm (U*X*Z) = traceNorm X := by
  have r := unitaries_le (unit_star u) (unit_star v) (U*X*Z)
  rw [← mul_assoc,← mul_assoc,u.1,one_mul,mul_assoc,v.2,mul_one] at r
  exact le_antisymm (unitaries_le u v _) r

theorem norm_conj (u : U ∈ unitary (Op H)) (X : Op H) : traceNorm (adjointAction U X) = traceNorm X := by
  rw [adjointAction_apply]; exact norm_unitaries u (unit_star u) X

#print axioms norm_continuous
#print axioms norm_left
#print axioms norm_adjoint
#print axioms norm_unitaries
end Stats
end RTwo
