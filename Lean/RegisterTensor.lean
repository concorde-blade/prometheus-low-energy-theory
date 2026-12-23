module

public import Amplify

public section
namespace RTwo
namespace Amp
open Symm Matrix
open scoped Kronecker
variable (I T : Type*) [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]

@[expose] noncomputable def sysM : Matrix I I ℂ →⋆ₐ[ℂ] Matrix (I × T) (I × T) ℂ where
  toFun X := X ⊗ₖ (1 : Matrix T T ℂ)
  map_zero' := zero_kronecker _
  map_one' := one_kronecker_one
  map_add' := fun X Y => add_kronecker X Y _
  map_mul' := by intro X Y; rw [← mul_kronecker_mul,mul_one]
  map_star' := by intro X; rw [star_eq_conjTranspose,star_eq_conjTranspose,conjTranspose_kronecker,conjTranspose_one]
  commutes' := by intro c; rw [Algebra.algebraMap_eq_smul_one,smul_kronecker,one_kronecker_one,
    Algebra.algebraMap_eq_smul_one]

@[expose] noncomputable def regM : Matrix T T ℂ →⋆ₐ[ℂ] Matrix (I × T) (I × T) ℂ where
  toFun Y := (1 : Matrix I I ℂ) ⊗ₖ Y
  map_zero' := kronecker_zero _
  map_one' := one_kronecker_one
  map_add' := fun X Y => kronecker_add _ X Y
  map_mul' := by intro X Y; rw [← mul_kronecker_mul,mul_one]
  map_star' := by intro X; rw [star_eq_conjTranspose,star_eq_conjTranspose,conjTranspose_kronecker,conjTranspose_one]
  commutes' := by intro c; rw [Algebra.algebraMap_eq_smul_one,kronecker_smul,one_kronecker_one,
    Algebra.algebraMap_eq_smul_one]

variable {I T}

theorem apart (X : Matrix I I ℂ) (Y : Matrix T T ℂ) : Commute (regM I T Y) (sysM I T X) := by
  change ((1 : Matrix I I ℂ) ⊗ₖ Y) * (X ⊗ₖ (1 : Matrix T T ℂ)) =
    (X ⊗ₖ (1 : Matrix T T ℂ)) * ((1 : Matrix I I ℂ) ⊗ₖ Y)
  rw [← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one,mul_one,one_mul]

variable {H F R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  [FiniteDimensional ℂ R] (b : OrthonormalBasis I ℂ H) (c : OrthonormalBasis T ℂ R)
  (d : OrthonormalBasis (I × T) ℂ F)

/-- Canonical X tensor identity and identity tensor Y. The site index
and the dimension cap of the many-body theorem are untouched. -/
@[expose] noncomputable def system : Op H →⋆ₐ[ℂ] Op F :=
  (coord d).symm.toStarAlgHom.comp ((sysM I T).comp (coord b).toStarAlgHom)

@[expose] noncomputable def register : Op R →⋆ₐ[ℂ] Op F :=
  (coord d).symm.toStarAlgHom.comp ((regM I T).comp (coord c).toStarAlgHom)

theorem sys_coord (X : Op H) : coord d (system b d X) = coord b X ⊗ₖ (1 : Matrix T T ℂ) :=
  (coord d).apply_symm_apply _

theorem reg_coord (Y : Op R) : coord d (register c d Y) = (1 : Matrix I I ℂ) ⊗ₖ coord c Y :=
  (coord d).apply_symm_apply _

theorem separated (X : Op H) (Y : Op R) : Commute (register c d Y) (system b d X) := by
  change register c d Y * system b d X = system b d X * register c d Y
  have inj : Function.Injective (coord d) := (coord d).injective
  apply inj; rw [map_mul,map_mul,sys_coord,reg_coord]
  exact (apart (coord b X) (coord c Y)).eq

theorem register_gate (K P U : Op H) (f : ℝ → Op R) (con : ∀ t, ‖f t‖ ≤ 1) :
    Response.external (system b d K) (system b d P) (system b d U) (fun t => register c d (f t)) :=
  ⟨fun t => separated b c d K (f t),fun t => separated b c d U (f t),
    fun t => separated b c d P (f t),fun t => (contraction _ _).trans (con t)⟩

#print axioms separated
#print axioms register_gate
end Amp
end RTwo
