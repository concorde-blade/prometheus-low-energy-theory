module

public import FlagRotations

public section
namespace RTwo
namespace Flag
open Symm Real Memory Relay
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Fin 2) ℂ H)

theorem angle_entries (l : ℝ) :
    gap l*sin (tilt l)^2 = -bottom l ∧ gap l*sin (tilt l)*cos (tilt l) = l ∧
    gap l*cos (tilt l)^2 = 1+(-bottom l) := by
  have p := gap_pos l
  have c := (eq_div_iff p.ne').mp (square_diff l)
  have d := (eq_div_iff p.ne').mp (mix l)
  have e := congrArg (fun s : ℝ => s*gap l) (cos_sq_add_sin_sq (tilt l))
  unfold bottom
  constructor; · linarith only [c,e]
  exact ⟨by linarith only [d],by linarith only [c,e]⟩

theorem diagonal (l : ℝ) : energy b l = turnBy b (tilt l) * (gap l • lineProj b 1) * star (turnBy b (tilt l)) := by
  obtain ⟨s,m,c⟩ := angle_entries l
  rw [energy,shifted,bare,X,mat_high,← mat_one b,mat_scale,mat_add,mat_scale,mat_add,
    turnBy,mat_star,mat_scale,mat_mul,mat_mul]
  simp only [zero_mul,mul_zero,mul_one,zero_add,add_zero]
  congr 1 <;> linarith only [s,m,c]

theorem on_basis (l : ℝ) : energy b l * turnBy b (tilt l) = turnBy b (tilt l) * (gap l • lineProj b 1) := by
  rw [diagonal,mul_assoc _ (star _),(turn_unit b _).1,mul_one]

theorem on_low (l : ℝ) : energy b l * (turnBy b (tilt l) * lineProj b 0) = 0 := by
  rw [← mul_assoc,on_basis,mul_assoc,smul_mul_assoc,(line_resolution b).orth 1 0 (by decide),smul_zero,mul_zero]

theorem on_high (l : ℝ) : energy b l * (turnBy b (tilt l) * lineProj b 1) =
    gap l • (turnBy b (tilt l) * lineProj b 1) := by
  rw [← mul_assoc,on_basis,mul_assoc,smul_mul_assoc,(line_resolution b).proj,mul_smul_comm]

theorem ground (l : ℝ) : Ground (bare b l) (bottom l) := by
  have ne : lineProj b 1 ≠ 1 := by
    intro h; have e := low_eq b; rw [h,sub_self] at e; exact line_ne_zero b 0 e.symm
  have gr := Sharp.ground_site ((line_resolution b).adj 1) ((line_resolution b).proj 1) ne (gap_pos l)
  rw [zero_smul,add_zero] at gr
  have r := turn_unit b (tilt l)
  have h : Ground (energy b l) 0 := by
    rw [diagonal]; simpa only [star_star] using gr.rotate (V:=star (turnBy b (tilt l)))
      (by rw [star_star]; exact r.2) (by rw [star_star]; exact r.1)
  have p := h.offset (bottom l)
  rw [zero_add,energy,shifted,shifted,add_assoc,← add_smul,neg_add_cancel,zero_smul,add_zero] at p
  exact p

/-- Full energy-window projectors; no formal two-state weights are assumed. -/
theorem spectral_test (l : ℝ) (f : ℝ → ℝ) : calcReal (energy b l) f * turnBy b (tilt l) =
    turnBy b (tilt l) * (f 0 • lineProj b 0 + f (gap l) • lineProj b 1) := by
  let V := turnBy b (tilt l)
  have z : energy b l*(V * lineProj b 0) = (0:ℝ) • (V * lineProj b 0) := by rw [zero_smul]; exact on_low _ _
  have lo := calc_eigen (energy_self b l) f z
  have hi := calc_eigen (energy_self b l) f (on_high b l)
  have id := (line_resolution b).full; rw [Fin.sum_univ_two] at id
  change calcReal _ _ * V = V * _
  rw [mul_add,mul_smul_comm,mul_smul_comm,← lo,← hi,← mul_add,← mul_add,id,mul_one]

#print axioms diagonal
#print axioms ground
#print axioms spectral_test
end Flag
end RTwo
