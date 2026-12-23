module

public import FlagPeak

public section
namespace RTwo
namespace Flag
open Symm Real Memory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Fin 2) ℂ H)

/-- The real two by two blocks act on the original complex Hilbert space. -/
@[expose] noncomputable def mat (w x y z : ℝ) : Op H :=
  (coord b).symm !![(w:ℂ), (x:ℂ); (y:ℂ), (z:ℂ)]

theorem mat_mul (a c d e f g h k : ℝ) :
    mat b a c d e * mat b f g h k = mat b (a*f+c*h) (a*g+c*k) (d*f+e*h) (d*g+e*k) := by
  rw [mat,mat,mat,← map_mul]; congr 1; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

theorem mat_star (a c d e : ℝ) : star (mat b a c d e) = mat b a d c e := by
  rw [mat,mat,← map_star]; congr 1; ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem mat_add (a c d e f g h k : ℝ) :
    mat b a c d e + mat b f g h k = mat b (a+f) (c+g) (d+h) (e+k) := by
  rw [mat,mat,mat,← map_add]; congr 1; ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem mat_scale (a c d e t : ℝ) : t • mat b a c d e = mat b (t*a) (t*c) (t*d) (t*e) := by
  rw [mat,mat,← Complex.coe_smul,← map_smul]; congr 1; ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem mat_one : mat b 1 0 0 1 = 1 := by
  rw [mat,← map_one (coord b).symm]; congr 1; ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem mat_zero : mat b 0 0 0 0 = 0 := by
  rw [mat,← map_zero (coord b).symm]; congr 1; ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem mat_low : lineProj b 0 = mat b 1 0 0 0 := by
  rw [lineProj,mat]; congr 1; ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem mat_high : lineProj b 1 = mat b 0 0 0 1 := by
  rw [lineProj,mat]; congr 1; ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem mat_lowering : arrow b 0 1 = mat b 0 1 0 0 := by
  rw [arrow,mat]; congr 1; ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem low_eq : 1-lineProj b 1 = lineProj b 0 := by
  have e := (line_resolution b).full; rw [Fin.sum_univ_two] at e
  exact sub_eq_of_eq_add e.symm

#print axioms mat_mul
#print axioms mat_high
end Flag
end RTwo
