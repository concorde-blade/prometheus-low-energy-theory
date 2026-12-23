module

public import FreeBoundary
public import Mathlib.LinearAlgebra.Trace

public section
namespace RTwo
namespace Stats
open Symm
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [Fintype I] [DecidableEq I]

@[expose] noncomputable def tr : Op H →ₗ[ℂ] ℂ :=
  (LinearMap.trace ℂ H).comp (ContinuousLinearMap.coeLM ℂ)

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem cycle (X Y : Op H) : tr (X*Y) = tr (Y*X) := LinearMap.trace_mul_comm ℂ X.toLinearMap Y.toLinearMap

theorem tr_coord (b : OrthonormalBasis I ℂ H) (X : Op H) : tr X = (coord b X).trace := by
  change LinearMap.trace ℂ H X.toLinearMap = (LinearMap.toMatrixOrthonormal b X.toLinearMap).trace
  rw [LinearMap.toMatrixOrthonormal_apply]; exact LinearMap.trace_eq_matrix_trace ℂ b.toBasis X.toLinearMap

theorem entry (b : OrthonormalBasis I ℂ H) (X : Op H) (i j : I) :
    coord b X i j = inner ℂ (b i) (X (b j)) :=
  LinearMap.toMatrixOrthonormal_apply_apply b X.toLinearMap i j

theorem tr_star (X : Op H) : tr (star X) = star (tr X) := by
  let b := stdOrthonormalBasis ℂ H
  rw [tr_coord b,map_star,Matrix.star_eq_conjTranspose,Matrix.trace_conjTranspose,tr_coord b]

theorem tr_diag (b : OrthonormalBasis I ℂ H) (e : I → ℝ) :
    tr (spectral (lineProj b) e) = ((∑ i, e i : ℝ) : ℂ) := by
  rw [tr_coord b,coord_spectral,Matrix.trace_diagonal,Complex.ofReal_sum]

theorem tr_line (b : OrthonormalBasis I ℂ H) (i : I) : tr (lineProj b i) = 1 := by
  rw [tr_coord b,coord_line,Matrix.trace_diagonal]; simp

theorem tr_pair (b : OrthonormalBasis I ℂ H) (e : I → ℝ) (Y : Op H) :
    tr (spectral (lineProj b) e * Y) = ∑ i, (e i:ℂ) * inner ℂ (b i) (Y (b i)) := by
  rw [tr_coord b,map_mul,coord_spectral,Matrix.trace]
  exact Finset.sum_congr rfl (fun i _ => by rw [Matrix.diag_apply,Matrix.diagonal_mul,entry])

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem tr_real (t : ℝ) (X : Op H) : tr (t • X) = (t:ℂ)*tr X := by
  rw [← Complex.coe_smul t X,map_smul,smul_eq_mul]

theorem trace_separates {X Y : Op H} (h : ∀ Z, tr (X*Z) = tr (Y*Z)) : X = Y := by
  let b := stdOrthonormalBasis ℂ H
  have inj : Function.Injective (coord b) := (coord b).injective
  apply inj; apply Matrix.ext; intro i j
  have x := h ((coord b).symm (Matrix.single j i 1))
  rw [tr_coord b,tr_coord b,map_mul,map_mul,(coord b).apply_symm_apply,Matrix.trace_mul_single,
    Matrix.trace_mul_single] at x
  simpa only [MulOpposite.op_one,one_smul] using x

@[expose] noncomputable def tracePair : Op H →ₗ[ℂ] (Op H →ₗ[ℂ] ℂ) where
  toFun X := tr.comp (LinearMap.mulLeft ℂ X)
  map_add' X Y := by ext Z : 1; exact (congrArg tr (add_mul X Y Z)).trans (map_add tr _ _)
  map_smul' t X := by ext Z : 1; exact (congrArg tr (smul_mul_assoc t X Z)).trans (map_smul tr _ _)

@[expose] noncomputable def pairing : Op H ≃ₗ[ℂ] (Op H →ₗ[ℂ] ℂ) :=
  LinearEquiv.ofInjectiveOfFinrankEq tracePair
    (fun _ _ h => trace_separates (fun Z => DFunLike.congr_fun h Z))
    (by rw [Module.finrank_linearMap,Module.finrank_self,mul_one])

#print axioms tr_pair
#print axioms trace_separates
#print axioms pairing
end Stats
end RTwo
