module

public import SpectralGate
public import Words

public section
namespace RTwo
namespace Response
open Symm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Z P X : Op H} {a b : ℝ}

theorem proj_contract (hp : star P = P) (idp : P*P = P) : ‖P‖ ≤ 1 := by
  have e : ‖star P * P‖ = ‖P‖ * ‖P‖ := CStarRing.norm_star_mul_self
  rw [hp,idp] at e
  nlinarith only [e]

omit [CompleteSpace H] in
theorem shrink {Y : Op H} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) : ‖X*Y‖ ≤ 1 := by
  simpa only [mul_one] using Reduction.bound_prod hx hy

omit [CompleteSpace H] in
theorem comm_padded (c : Commute X Z) (p : Commute X P) (a : ℝ) : Commute X (padded P Z a) :=
  ((p.mul_right c).mul_right p).add_right (((Commute.one_right _).sub_right p).smul_right a)

omit [CompleteSpace H] in
theorem pad_eigen (idp : P*P = P) (Z : Op H) (a : ℝ) : padded P Z a * (1-P) = a • (1-P) := by
  have h : P*(1-P) = 0 := by rw [mul_sub,mul_one,idp,sub_self]
  rw [padded,add_mul,mul_assoc,h,mul_zero,zero_add,smul_mul_assoc,sub_mul,one_mul,h,sub_zero]

variable [FiniteDimensional ℂ H]

theorem support (az : star Z = Z) (hp : star P = P) (idp : P*P = P)
    (g : ℝ → ℝ) (ga : g a = 0) :
    let D := padded P Z a
    P * calcReal D g = calcReal D g ∧ calcReal D g * P = calcReal D g := by
  have ad := padded_self a hp az
  have r := calc_eigen ad g (pad_eigen idp Z a)
  rw [ga,zero_smul,mul_sub,mul_one,sub_eq_zero] at r
  exact ⟨by simpa only [star_mul,hp,calc_self ad] using congrArg star r.symm,r.symm⟩

theorem closed_contract (az : star Z = Z) (b : ℝ) : ‖calcReal Z (closedWindow b)‖ ≤ 1 := by
  obtain ⟨u,e,rfl⟩ := finite_resolution Z az
  have sp := line_resolution u; rw [real_of_resolution sp]
  apply sp.contract <;> intro i <;> simp only [Function.comp_apply,closedWindow] <;> split <;> norm_num

theorem switch_closed (az : star Z = Z) (h : b < a) :
    let e := calcReal Z (closedWindow b)
    let s := calcReal Z (Ramp.cut a b)
    e*s = e ∧ s*e = e := by
  dsimp only; rw [calc_mul az,calc_mul az]
  constructor <;> congr 1 <;> funext t <;> by_cases ht : t ≤ b
  · simp [closedWindow,ht,Ramp.below h ht]
  · simp [closedWindow,ht]
  · simp [closedWindow,ht,Ramp.below h ht]
  · simp [closedWindow,ht]

/-- Agreement on all scalar atoms strictly below a suffices, even when
values at distinct energies are noncommuting operators. -/
theorem spectral_transfer {D : Op H} (az : star Z = Z) (ad : star D = D) (h : b < a)
    (agree : ∀ t, t < a → bin Z t = bin D t) (f : ℝ → Op H) :
    gate Z f * calcReal D (Ramp.cut a b) = gate D f * calcReal D (Ramp.cut a b) := by
  apply bin_detect ad; intro t
  rw [mul_assoc,mul_assoc (gate D f),times_bin ad,mul_smul_comm,mul_smul_comm,on_bin ad]
  by_cases lt : t < a
  · rw [← agree t lt,on_bin az]
  · rw [Ramp.above h _ (le_of_not_gt lt),zero_smul,zero_smul]

#print axioms support
#print axioms spectral_transfer
end Response
end RTwo
