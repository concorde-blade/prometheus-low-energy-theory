module

public import CutoffTrap

public section
namespace RTwo
namespace Trap
open Symm Memory Response
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Fin 3) ℂ H)

theorem window_norm (t : ℝ) (nt : 0 ≤ t) :
    let P := calcReal (diag b) (closedWindow t)
    ‖P * block b * P‖ ≤ t := by
  let P := calcReal (diag b) (closedWindow t)
  have adj : star (diag b) = diag b := (line_resolution b).self _
  have self : star P = P := calc_self adj _
  have idp : P*P = P := by
    unfold P; rw [calc_mul adj]; congr 1; ext s; unfold closedWindow; split <;> simp
  have r : ‖row b * P‖ ≤ Real.sqrt t := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _); intro x
    have w := cutoff b t nt (P x) (congrArg (fun T : Op H => T x) idp)
    rw [measured] at w
    have o : ‖P x‖ ≤ ‖x‖ := by simpa only [one_mul] using P.le_of_opNorm_le (proj_contract self idp) x
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt nt]
    exact w.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) o 2) nt)
  have n := pow_le_pow_left₀ (norm_nonneg _) r 2
  rw [Real.sq_sqrt nt,sq,← CStarRing.norm_star_mul_self,star_mul,self,← mul_assoc,mul_assoc P (star (row b))] at n
  exact n

theorem extremizer : ∃ v, 0 < form (diag b) v ∧ form (block b) v = (3/2:ℝ) * form (diag b) v := by
  obtain ⟨x,hx⟩ : ∃ x, arrow b 1 2 x ≠ 0 := by
    by_contra! h
    have eq : arrow b 1 2 = 0 := by ext y; exact h y
    have t := Flag.arrow_unit b 1 2; rw [eq,norm_zero] at t; exact zero_ne_one t
  let V := (2:ℝ) • arrow b 1 2 + lineProj b 2
  have a : lineProj b 1*V = (2:ℝ) • arrow b 1 2 := by
    unfold V; rw [Memory.cell,Memory.cell,mul_add,mul_smul_comm,arrow_mul,arrow_zero b 1 1 2 2 (by decide),add_zero]
  have c : arrow b 1 2*V = arrow b 1 2 := by
    unfold V; rw [Memory.cell,mul_add,mul_smul_comm,arrow_zero b 1 2 1 2 (by decide),smul_zero,zero_add,arrow_mul]
  have r : lineProj b 1 (V x) = (2:ℝ) • arrow b 1 2 x := congrArg (fun T : Op H => T x) a
  have s : arrow b 1 2 (V x) = arrow b 1 2 x := congrArg (fun T : Op H => T x) c
  refine ⟨V x,?_⟩
  have combine (v : H) : (2:ℝ) • v + v = (3:ℝ) • v := by
    rw [show (3:ℝ) = 2+1 by norm_num,add_smul,one_smul]
  rw [energy,measured,r,s,combine,norm_smul,norm_smul]
  norm_num
  have h := norm_pos_iff.mpr hx
  constructor
  · positivity
  · ring

/-- Every closed cutoff works, but the relative optimum on superpositions
is strictly larger. The cutoff norm and the relative test use the same B. -/
theorem sharp :
    (∀ t : ℝ, 0 ≤ t →
      let P := calcReal (diag b) (closedWindow t)
      ‖P * block b * P‖ ≤ t) ∧
    (∀ c : ℝ, (∀ x, form (block b) x ≤ c * form (diag b) x) ↔ (3/2:ℝ) ≤ c) := by
  refine ⟨window_norm b,fun c => ⟨?_,?_⟩⟩
  · intro h; obtain ⟨v,p,e⟩ := extremizer b
    exact le_of_mul_le_mul_right (e.symm.le.trans (h v)) p
  · intro h x; rw [energy,measured]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right h (by positivity))
    nlinarith only [sq_nonneg (‖lineProj b 1 x‖-2*‖arrow b 1 2 x‖)]

#print axioms window_norm
#print axioms extremizer
#print axioms sharp
end Trap
end RTwo
