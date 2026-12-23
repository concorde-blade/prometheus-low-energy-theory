module

public import PriceEdge
public import FlagProbe

public section
namespace RTwo
namespace Trap
open Symm Memory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Fin 3) ℂ H)
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

@[expose] noncomputable def diag : Op H := spectral (lineProj b) ![0,1,2]
@[expose] noncomputable def row : Op H := lineProj b 1 + arrow b 1 2
@[expose] noncomputable def block : Op H := star (row b)*row b

theorem expand : block b = lineProj b 1 + arrow b 1 2 + arrow b 2 1 + lineProj b 2 := by
  rw [block,row,Memory.cell,Memory.cell,star_add,arrow_star,arrow_star,add_mul,mul_add,mul_add,
    arrow_mul,arrow_mul,arrow_mul,arrow_mul,add_assoc (arrow b 1 1 + arrow b 1 2)]

theorem measured (x : H) : form (block b) x = ‖lineProj b 1 x + arrow b 1 2 x‖^2 := by
  have h := dress_form 1 (row b) x
  rw [mul_one] at h
  exact h.trans (real_inner_self_eq_norm_sq _)

theorem channel (x : H) : ‖arrow b 1 2 x‖^2 = ‖lineProj b 2 x‖^2 := by
  have h := dress_form 1 (arrow b 1 2) x
  rw [mul_one,arrow_star,arrow_mul,← Memory.cell,projection_form ((line_resolution b).adj 2)
    ((line_resolution b).proj 2)] at h
  exact (h.trans (real_inner_self_eq_norm_sq _)).symm

theorem energy (x : H) : form (diag b) x = ‖lineProj b 1 x‖^2 + 2*‖arrow b 1 2 x‖^2 := by
  rw [diag,spectral_form (line_resolution b),Fin.sum_univ_three,channel]
  simp

theorem restrained (t : ℝ) (x : H) (h : calcReal (diag b) (closedWindow t) x = x)
    (j : Fin 3) (lt : t < (![0,1,2] : Fin 3 → ℝ) j) : lineProj b j x = 0 := by
  have k : lineProj b j * calcReal (diag b) (closedWindow t) = 0 := by
    rw [diag,real_of_resolution (line_resolution b),spectral_row (line_resolution b),
      Function.comp_apply,closedWindow,ite_eq_right (not_le.mpr lt),zero_smul]
  rw [← h]; exact congrArg (fun T : Op H => T x) k

theorem cutoff (t : ℝ) (nt : 0 ≤ t) (x : H) (h : calcReal (diag b) (closedWindow t) x = x) :
    form (block b) x ≤ t*‖x‖^2 := by
  rw [measured]
  have e := proj_squares (line_resolution b) x
  rw [Fin.sum_univ_three,← channel] at e
  by_cases l : t < 2
  · have z : arrow b 1 2 x = 0 := by
      have a := channel b x
      rw [restrained b t x h 2 l,norm_zero] at a
      exact norm_eq_zero.mp (by nlinarith only [a])
    rw [z,add_zero]
    by_cases m : t < 1
    · rw [restrained b t x h 1 m,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg nt (sq_nonneg _)
    · nlinarith only [e,sq_nonneg ‖lineProj b 0 x‖,sq_nonneg ‖arrow b 1 2 x‖,
        mul_nonneg (sub_nonneg.mpr (le_of_not_gt m)) (sq_nonneg ‖x‖)]
  · refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    nlinarith only [e,sq_nonneg ‖lineProj b 0 x‖,sq_nonneg (‖lineProj b 1 x‖-‖arrow b 1 2 x‖),
      mul_nonneg (sub_nonneg.mpr (le_of_not_gt l)) (sq_nonneg ‖x‖)]

#print axioms cutoff
end Trap
end RTwo
