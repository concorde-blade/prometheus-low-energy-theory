module

public import GibbsMatrices

public section
namespace RTwo
namespace Thermal
open Symm Stats ROne
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [Fintype I] [DecidableEq I] (b : OrthonormalBasis I ℂ H) {β c : ℝ}
  {X : Op H} {e : I → ℝ}

theorem column_square (Y : Op H) (i : I) : (∑ j, ‖coord b Y j i‖^2) ≤ ‖Y‖^2 := by
  simp only [entry,b.sum_sq_norm_inner_right]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  simpa only [b.norm_eq_one,mul_one] using Y.le_opNorm (b i)

theorem row_square (Y : Op H) (i : I) : (∑ j, ‖coord b Y i j‖^2) ≤ ‖Y‖^2 := by
  have h := column_square b (star Y) i
  rw [norm_star Y] at h
  simpa only [map_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,norm_star] using h

theorem row_column (X Y : Op H) (i : I) : (∑ j, ‖coord b X i j‖*‖coord b Y j i‖) ≤ ‖X‖*‖Y‖ := by
  apply le_of_sq_le_sq _ (by positivity); rw [mul_pow]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ (fun j => ‖coord b X i j‖) (fun j => ‖coord b Y j i‖)).trans
    (mul_le_mul (row_square b X i) (column_square b Y i) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _))

theorem nonzero_block {i j : I} (ne : coord b X i j ≠ 0) : lineProj b i * X * lineProj b j ≠ 0 := by
  intro h
  have eq := congrArg (fun x => coord b x i j) h
  simp only [map_mul,coord_line,Matrix.mul_diagonal,Matrix.diagonal_mul,ite_true,one_mul,mul_one,
    map_zero,Matrix.zero_apply] at eq
  exact ne eq

theorem payment (hb : 0 ≤ β) (down : ∀ i j, lineProj b i*X*lineProj b j ≠ 0 → e i+c ≤ e j)
    (Y : Op H) (i j : I) :
    ‖coord b X i j * (weight β (e j):ℂ) * coord b Y j i‖ ≤
      weight β (e i) * weight β c * (‖coord b X i j‖ * ‖coord b Y j i‖) := by
  by_cases ne : coord b X i j = 0
  · simp [ne]
  have le := weight_anti hb (down i j (nonzero_block b ne))
  rw [weight_add] at le
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_pos _ _).le,mul_comm ‖coord b X i j‖,
    mul_assoc]
  exact mul_le_mul_of_nonneg_right le (by positivity)

/-- Direct finite-dimensional trace estimate. After moving the Boltzmann
factor to the output energy, use Cauchy--Schwarz once per output row.
No imaginary-time operator norm, rank factor or spectral spacing. -/
theorem trace_payment (hb : 0 ≤ β) (down : ∀ i j, lineProj b i*X*lineProj b j ≠ 0 → e i+c ≤ e j) :
    traceNorm (X*heat (spectral (lineProj b) e) β) ≤
      partition (spectral (lineProj b) e) β * weight β c * ‖X‖ := by
  rw [partition_diag,heat,real_of_resolution (line_resolution b)]
  have nn := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => (weight_pos β (e i)).le)
  apply testing (mul_nonneg (mul_nonneg nn (weight_pos _ _).le) (norm_nonneg _))
  intro Y hy
  rw [tr_coord b,map_mul,map_mul,coord_spectral,Matrix.trace,Finset.sum_mul,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum; intro i _
  rw [Matrix.diag_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Function.comp_apply]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun j _ => payment b hb down Y i j)).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((row_column b X Y i).trans (mul_le_of_le_one_right (norm_nonneg _) hy))
    (mul_nonneg (weight_pos _ _).le (weight_pos _ _).le)

theorem activated [Nontrivial H] (hb : 0 ≤ β)
    (down : ∀ i j, lineProj b i*X*lineProj b j ≠ 0 → e i+c ≤ e j) :
    traceNorm (X*gibbs (spectral (lineProj b) e) β) ≤ weight β c * ‖X‖ := by
  have z := partition_pos ((line_resolution b).self e) β
  rw [gibbs,mul_smul_comm,norm_real,abs_of_pos (inv_pos.mpr z),inv_mul_le_iff₀ z,← mul_assoc]
  exact trace_payment b hb down

#print axioms row_column
#print axioms trace_payment
#print axioms activated
end Thermal
end RTwo
