module

public import FlagReadout

public section
namespace RTwo
namespace Flag
open Symm Real Memory Relay Stats Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Fin 2) ℂ H)

theorem arrow_unit {I : Type*} [Fintype I] [DecidableEq I] (c : OrthonormalBasis I ℂ H) (i j : I) :
    ‖arrow c i j‖ = 1 := by
  have neq : arrow c i j ≠ 0 := by
    intro h; apply line_ne_zero c i; rw [Memory.cell,← arrow_mul c i j i,h,zero_mul]
  have ne : arrow c j j ≠ 0 := by rw [← Memory.cell]; exact line_ne_zero c _
  have h := CStarRing.norm_star_mul_self (x:=arrow c j j)
  rw [arrow_star,arrow_mul] at h
  have one : ‖arrow c j j‖ = 1 := by
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr ne) (h.symm.trans (mul_one _).symm)
  have d := CStarRing.norm_star_mul_self (x:=arrow c i j)
  rw [arrow_star,arrow_mul,one] at d
  nlinarith only [norm_pos_iff.mpr neq,d]

theorem one_sided (l : ℝ) :
    let O := arrow b 0 1
    let P := lineProj b 0
    ‖O‖ = 1 ∧ O*P = 0 ∧ O*P = P*O*P ∧ P*O = O ∧ ¬Commute P O ∧
      tr (start b l*O) = ((-(l/gap l):ℝ):ℂ) := by
  let O := arrow b 0 1
  let P := lineProj b 0
  have lo : O*P = 0 := by rw [show P = arrow b 0 0 from Memory.cell _ _]; exact arrow_zero b _ _ _ _ (by decide)
  have hi : P*O = O := by rw [show P = arrow b 0 0 from Memory.cell _ _]; exact arrow_mul b _ _ _
  refine ⟨arrow_unit b 0 1,lo,by rw [hi],hi,?_,?_⟩
  · intro h; have z : O = 0 := hi.symm.trans (h.eq.trans lo)
    have a : ‖O‖ = 1 := arrow_unit b 0 1; rw [z,norm_zero] at a; exact zero_ne_one a
  have e : P*(star (turnBy b (tilt l))*O*turnBy b (tilt l))*P = (-(l/gap l)) • P := by
    unfold P O; rw [mat_low,mat_lowering,turnBy,mat_star,mat_mul,mat_mul,mat_mul,mat_mul,mat_scale]
    simp only [mul_zero,zero_mul,one_mul,mul_one,add_zero,zero_add]; congr 1
    linarith only [mix l]
  rw [start_expect,e,tr_real,tr_line,mul_one]

theorem wrong_probe (l : ℝ) :
    lineProj b 0*X b*lineProj b 0 = 0 ∧ readout b l (X b) = (1/gap l)^2 := by
  refine ⟨by simp [mat_low,X,mat_mul,mat_zero],?_⟩
  let V := turnBy b (tilt l)
  have e : X b*V = V*(star V*X b*V) := by rw [← mul_assoc,← mul_assoc,(turn_unit b _).2,one_mul]
  let Y := star V*X b*V
  have p : lineProj b 0*(star Y*lineProj b 1*Y)*lineProj b 0 = (1/gap l)^2 • lineProj b 0 := by
    unfold Y V X turnBy
    rw [mat_low,mat_high,mat_star,mat_mul,mat_mul,mat_star,mat_mul,mat_mul,mat_mul,mat_mul,mat_scale]
    simp only [mul_zero,zero_mul,one_mul,mul_one,add_zero,zero_add]; congr 1
    rw [← square_diff l]; ring
  rw [readout_basis b l e,p,tr_real,tr_line,mul_one,Complex.ofReal_re]

theorem high_limit : Tendsto (fun l => readout b l (X b)) (𝓝 0) (𝓝 1) := by
  simp only [(wrong_probe b _).2]
  simpa only [Pi.div_apply,div_one,one_pow] using
    ((tendsto_const_nhds (x:=(1:ℝ))).div gap_at_zero one_ne_zero).pow 2

theorem linear_limit : Tendsto (fun l => (tr (start b l*arrow b 0 1)).re/l) (𝓝[>] 0) (𝓝 (-1)) := by
  have z := (gap_at_zero.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))).inv₀ one_ne_zero
  rw [inv_one] at z
  apply z.neg.congr'; filter_upwards [self_mem_nhdsWithin] with l hl
  have h := (one_sided b l).2.2.2.2.2
  change 0 < l at hl; rw [h,Complex.ofReal_re]; have p := gap_pos l; field_simp

#print axioms one_sided
#print axioms wrong_probe
#print axioms linear_limit
end Flag
end RTwo
