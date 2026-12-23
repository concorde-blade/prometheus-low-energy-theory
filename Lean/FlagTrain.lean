module

public import FlagSpectrum

public section
namespace RTwo
namespace Flag
open Symm Real Memory Relay NormedSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Fin 2) ℂ H)

@[expose] noncomputable def wait (l : ℝ) := exp ((π/gap l) • clock (energy b l))
@[expose] noncomputable def step (l : ℝ) := wait b l * Z b

theorem wait_low (l : ℝ) : wait b l * (turnBy b (tilt l)*lineProj b 0) = turnBy b (tilt l)*lineProj b 0 := by
  let P := turnBy b (tilt l)*lineProj b 0
  have h : ((π/gap l) • clock (energy b l))*P = (0:ℂ) • P := by
    rw [smul_mul_assoc,clock,smul_mul_assoc,on_low,smul_zero,smul_zero,zero_smul]
  simpa only [wait,P,Complex.exp_zero,one_smul] using exp_column h

theorem wait_high (l : ℝ) : wait b l * (turnBy b (tilt l)*lineProj b 1) = -(turnBy b (tilt l)*lineProj b 1) := by
  let P := turnBy b (tilt l)*lineProj b 1
  have h : ((π/gap l) • clock (energy b l))*P = -((π:ℂ)*Complex.I) • P := by
    rw [smul_mul_assoc,clock,smul_mul_assoc,on_high,← Complex.coe_smul (π/gap l),
      ← Complex.coe_smul (gap l),smul_smul,smul_smul,Complex.ofReal_div]
    have a : (gap l:ℂ) ≠ 0 := by exact_mod_cast (gap_pos l).ne'
    change _ • P = _ • P
    congr 1; field_simp
  simpa only [wait,P,Complex.exp_neg,Complex.exp_pi_mul_I,inv_neg,inv_one,neg_one_smul] using exp_column h

theorem waiting (l : ℝ) : wait b l * turnBy b (tilt l) = turnBy b (tilt l) * Z b := by
  have id := (line_resolution b).full; rw [Fin.sum_univ_two] at id
  calc
    _ = wait b l * (turnBy b (tilt l) * (lineProj b 0 + lineProj b 1)) := by rw [id,mul_one]
    _ = _ := by rw [mul_add,mul_add,wait_low,wait_high,Z_diff,mul_sub,sub_eq_add_neg]

theorem one_cycle (l : ℝ) : step b l * turnBy b (tilt l) = turnBy b (tilt l) * turnBy b (angle l) := by
  let V := turnBy b (tilt l)
  have pulse' : Z b*V = V*(Z b*turnBy b (angle l)) := by
    rw [← Z_pulse]; change Z b*V = V*(star V*Z b*V)
    rw [← mul_assoc,← mul_assoc,(turn_unit b _).2,one_mul]
  have s : Z b*Z b = 1 := by simpa only [Z,mat_star] using (Z_unit b).1
  change (wait b l * Z b) * V = V * _
  rw [mul_assoc,pulse',← mul_assoc,waiting,mul_assoc,← mul_assoc (Z b),s,one_mul]

theorem train (l : ℝ) (n : ℕ) : step b l ^ n * turnBy b (tilt l) = turnBy b (tilt l) * turnBy b (n*angle l) := by
  rw [← turn_power]; induction n with
  | zero => rw [pow_zero,pow_zero,one_mul,mul_one]
  | succ n ih => rw [pow_succ,mul_assoc,one_cycle,← mul_assoc,ih,mul_assoc,← pow_succ]

#print axioms waiting
#print axioms train
end Flag
end RTwo
