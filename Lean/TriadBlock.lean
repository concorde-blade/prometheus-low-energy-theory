module

public import TriadObstruction

public section
namespace RTwo
namespace Triad
open ROne Symm Memory Real
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Fin 3) ℂ H)

/-- Real 0,2 block plus an independent spectator at label 1. -/
@[expose] noncomputable def block (w x y z p : ℝ) : Op H :=
  (coord b).symm !![(w:ℂ),0,(x:ℂ); 0,(p:ℂ),0; (y:ℂ),0,(z:ℂ)]

theorem block_mul (a c d e p f g h k q : ℝ) :
    block b a c d e p * block b f g h k q = block b (a*f+c*h) (a*g+c*k) (d*f+e*h) (d*g+e*k) (p*q) := by
  rw [block,block,block,← map_mul]; congr 1; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three]

theorem block_star (a c d e p : ℝ) : star (block b a c d e p) = block b a d c e p := by
  rw [block,block,← map_star]; congr 1; ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem block_one : block b 1 0 0 1 1 = 1 := by
  rw [block,← map_one (coord b).symm]; congr 1; ext i j
  fin_cases i <;> fin_cases j <;> simp

@[expose] noncomputable def mixing (l : ℝ) := block b (cos (Flag.tilt l)) (sin (Flag.tilt l))
  (-sin (Flag.tilt l)) (cos (Flag.tilt l)) 1

@[expose] noncomputable def bare (l : ℝ) := lineProj b 2 + l • (arrow b 0 2 + arrow b 2 0)
@[expose] noncomputable def offset (l : ℝ) := -Flag.bottom l
@[expose] noncomputable def cost (l : ℝ) := shifted (bare b l) (offset l)
@[expose] noncomputable def middle (s : ℝ) := s • lineProj b 1
@[expose] noncomputable def diagonal (l : ℝ) := middle b (offset l) + Flag.gap l • lineProj b 2

theorem mixing_unit (l : ℝ) : mixing b l ∈ unitary (Op H) := by
  have r := cos_sq_add_sin_sq (Flag.tilt l)
  constructor <;> rw [mixing,block_star,block_mul,← block_one b] <;> congr 1 <;> first | ring1 | linarith only [r]

theorem block_diag (l : ℝ) : diagonal b l = block b 0 0 0 (Flag.gap l) (offset l) := by
  apply (show Function.Injective (coord b) from (coord b).injective)
  rw [diagonal,middle,map_add,coord_scalar,coord_scalar,coord_line,coord_line,block,(coord b).apply_symm_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem block_cost (l : ℝ) : cost b l = block b (offset l) l l (1+offset l) (offset l) := by
  apply (show Function.Injective (coord b) from (coord b).injective)
  rw [cost,shifted,bare,map_add,map_add,coord_scalar,coord_scalar,map_one,coord_line,map_add,arrow,arrow,
    (coord b).apply_symm_apply,(coord b).apply_symm_apply,block,(coord b).apply_symm_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem cost_diagonal (l : ℝ) : cost b l = mixing b l * diagonal b l * star (mixing b l) := by
  obtain ⟨s,m,c⟩ := Flag.angle_entries l
  rw [block_cost,mixing,block_diag,block_star,block_mul,block_mul]
  simp only [zero_mul,mul_zero,mul_one,one_mul,zero_add,add_zero,offset]
  congr 1 <;> linarith only [s,m,c]

theorem cost_on_basis (l : ℝ) : cost b l * mixing b l = mixing b l * diagonal b l := by
  rw [cost_diagonal,mul_assoc _ (star _),(mixing_unit b l).1,mul_one]

#print axioms mixing_unit
#print axioms cost_diagonal
#print axioms cost_on_basis
end Triad
end RTwo
