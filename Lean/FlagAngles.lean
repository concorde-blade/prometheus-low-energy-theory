module

public import SharpAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

public section
namespace RTwo
namespace Flag
open Real Filter Topology

@[expose] noncomputable def gap (l : ℝ) := √(1+4*l^2)
@[expose] noncomputable def angle (l : ℝ) := arctan (2*l)
@[expose] noncomputable def tilt (l : ℝ) := angle l / 2
@[expose] noncomputable def bottom (l : ℝ) := (1-gap l)/2
@[expose] noncomputable def pulse (l : ℝ) (n : ℕ) := sin (n*angle l)^2
@[expose] noncomputable def nearest (l : ℝ) := ⌊π / (2*angle l) + 1/2⌋₊

variable {l : ℝ}

theorem gap_pos (l : ℝ) : 0 < gap l := by unfold gap; positivity
theorem gap_sq (l : ℝ) : gap l ^ 2 = 1+4*l^2 := Real.sq_sqrt (by positivity)
theorem gap_large (l : ℝ) : 2*l < gap l := by
  by_contra! h; have p := gap_pos l
  nlinarith only [gap_sq l, pow_le_pow_left₀ p.le h 2]

theorem gap_at_zero : Tendsto gap (𝓝 0) (𝓝 1) := by
  have c : Continuous gap := by unfold gap; fun_prop
  simpa only [gap,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero,sqrt_one]
    using c.tendsto 0

theorem angle_pos (h : 0 < l) : 0 < angle l := Real.arctan_pos.mpr (by positivity)

theorem angle_at_zero : Tendsto angle (𝓝 0) (𝓝 0) := by
  have c : Continuous angle := by unfold angle; fun_prop
  simpa only [angle,mul_zero,arctan_zero] using c.tendsto 0

theorem sin_angle (l : ℝ) : sin (angle l) = 2*l/gap l := by
  rw [angle,sin_arctan,gap,show (2*l)^2 = 4*l^2 by ring]

theorem cos_angle (l : ℝ) : cos (angle l) = 1/gap l := by
  rw [angle,cos_arctan,gap,show (2*l)^2 = 4*l^2 by ring]

theorem twice (l : ℝ) : 2*tilt l = angle l := by unfold tilt; ring

theorem square_diff (l : ℝ) : cos (tilt l)^2 - sin (tilt l)^2 = 1/gap l := by
  rw [← cos_two_mul',twice,cos_angle]

theorem mix (l : ℝ) : sin (tilt l)*cos (tilt l) = l/gap l := by
  have h := sin_angle l; rw [← twice l,sin_two_mul,mul_div_assoc] at h
  linarith only [h]

theorem weight (l : ℝ) : cos (tilt l)^2 = (1+1/gap l)/2 := by
  linarith only [square_diff l,cos_sq_add_sin_sq (tilt l)]

#print axioms mix
#print axioms weight
end Flag
end RTwo
