module

public import TwoDuhamel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public section
namespace RTwo
namespace StepIntegral
open NormedSpace ROne intervalIntegral
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The second Taylor error with arbitrary fixed left and right factors.
Differentiate the tangent extrapolation to time one. -/
theorem tangent (B q L R : A) :
    L * (evolve B 1 q - (q + bracket q B)) * R =
      ∫ t in (0:ℝ)..1, L * ((1-t) • evolve B t (bracket (bracket q B) B)) * R := by
  let v (t : ℝ) := evolve B t q + (1-t) • evolve B t (bracket q B)
  let f (t : ℝ) := (1-t) • evolve B t (bracket (bracket q B) B)
  have dv (t : ℝ) : HasDerivAt v (f t) t := by
    have d := (evolve_deriv B q t).add (((hasDerivAt_id' t).const_sub (1:ℝ)).smul
      (evolve_deriv B (bracket q B) t))
    simp only [neg_smul,one_smul] at d
    convert d using 1
    unfold f; abel
  have c : Continuous (fun t => L * f t * R) := by
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
    unfold f evolve; fun_prop
  have r := integral_eq_sub_of_hasDerivAt (a:=0) (b:=1) (f:=fun t => L * v t * R)
    (f':=fun t => L * f t * R) (fun t _ => ((dv t).const_mul L).mul_const R)
    (c.intervalIntegrable _ _)
  rw [show v 1 = evolve B 1 q by simp [v],show v 0 = q + bracket q B by simp [v,evolve],
    ← sub_mul,← mul_sub] at r
  exact r.symm

variable [StarRing A] [CStarRing A] {B : A}

theorem second_eq (hb : star B = -B) (q : A) :
    second (exp B) q B =
      ∫ t in (0:ℝ)..1, (1-t) • evolve B t (bracket (bracket q B) B) := by
  simpa only [second,star_exp,hb,evolve,one_smul,one_mul,mul_one] using tangent B q 1 1

/-- In the new coordinates the exponential has elapsed time 1-t, not t. -/
theorem shifted_eq (hb : star B = -B) (q : A) :
    exp B * second (exp B) q B * star (exp B) =
      ∫ t in (0:ℝ)..1, (1-t) • evolve (-B) (1-t) (bracket (bracket q B) B) := by
  have e : second (exp B) q B = evolve B 1 q - (q + bracket q B) := by
    rw [second,evolve,star_exp,hb,one_smul,one_smul]
  rw [e,tangent]
  apply integral_congr; intro t _; dsimp only
  rw [mul_smul_comm,smul_mul_assoc,evolve_difference,neg_neg,star_exp,hb]
  simp only [evolve,neg_neg,one_smul]

variable {J K : Type*} [Fintype J] {G : Geometry J A} {Q : J → A}

/-- S11 for the same update as the exact column step S12. -/
theorem updated_eq (x : LayerState G.loc Q) (r : ℕ) (p : Joint K Q) (e : K → J → ℝ) (j : J) :
    let B := generator p e G r (trunc x r)
    let L := remainder p e G r (trunc x r) (defects x) j
    updated x r p e (exp B) j = Q j * (exp B * L * exp (-B) +
      ∫ t in (0:ℝ)..1, (1-t) • evolve (-B) (1-t) (bracket (bracket (Q j) B) B)) := by
  intro B L
  have h : star B = -B := skew p e G r (trunc x r)
  rw [updated,shifted_eq h,star_exp,h]

#print axioms tangent
#print axioms second_eq
#print axioms shifted_eq
#print axioms updated_eq
end StepIntegral
end RTwo
