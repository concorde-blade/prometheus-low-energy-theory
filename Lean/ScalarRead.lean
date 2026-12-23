module

public import LineMass

public section
namespace RTwo
namespace Lines
open Symm Amp Response
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem complex_scalar (Z : Op ℂ) : Z = Z 1 • (1:Op ℂ) := by
  apply ContinuousLinearMap.ext; intro z
  change Z z = Z 1 * z
  rw [mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]

theorem complex_star (Z : Op ℂ) : star Z 1 = star (Z 1) := by
  rw [complex_scalar Z,star_smul,star_one]
  change star (Z 1) * 1 = star (Z 1 * 1); simp

@[expose] noncomputable def silent (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Op ℂ →⋆ₐ[ℂ] Op H where
  toFun Z := Z 1 • (1:Op H)
  map_zero' := by simp
  map_one' := by simp
  map_add' := by intro X Y; exact add_smul (X 1) (Y 1) (1:Op H)
  map_mul' := by
    intro X Y
    have e : (X*Y) 1 = X 1 * Y 1 := by
      rw [complex_scalar X]; change X 1 * Y 1 = X 1 * 1 * Y 1; rw [mul_one]
    rw [e,smul_mul_assoc,one_mul,smul_smul]
  map_star' := by intro X; rw [complex_star,star_smul,star_one]
  commutes' := by intro z; simp [Algebra.algebraMap_eq_smul_one]

@[expose] noncomputable def plain (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] := StarAlgHom.id ℂ (Op H)

theorem silent_sep (X : Op H) (Y : Op ℂ) : Commute (silent H Y) (plain H X) := by
  change (Y 1 • (1:Op H))*X = X*(Y 1 • 1)
  rw [smul_mul_assoc,mul_smul_comm,one_mul,mul_one]

@[expose] noncomputable def scalarRead (f : ℝ → ℝ) (t : ℝ) := f t • (1:Op ℂ)

theorem scalar_contract {f : ℝ → ℝ} (h : ∀ t, |f t| ≤ 1) (t : ℝ) : ‖scalarRead f t‖ ≤ 1 := by
  rw [scalarRead,norm_smul,Real.norm_eq_abs,norm_one,mul_one]; exact h _

variable [FiniteDimensional ℂ H] {A : Op H}

theorem scalar_gate (ha : star A = A) (f : ℝ → ℝ) :
    jointGate (plain H) (silent H) A (scalarRead f) = calcReal A f := by
  rw [joint_gate _ _ ha silent_sep]
  have e : (fun t => silent H (scalarRead f t)) = fun t => f t • (1:Op H) := by
    funext t; rw [scalarRead,real_smul,map_one]
  rw [e]; exact gate_real ha f

#print axioms silent_sep
#print axioms scalar_gate
end Lines
end RTwo
