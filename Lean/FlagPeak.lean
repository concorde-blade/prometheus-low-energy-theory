module

public import FlagLimits

public section
namespace RTwo
namespace Flag
open Filter Topology Real

theorem rounding {l : ℝ} (hl : 0 < l) :
    π/2-angle l/2 ≤ nearest l*angle l ∧ nearest l*angle l ≤ π/2+angle l/2 := by
  have a := angle_pos hl; have p := Real.pi_pos
  have lo : (nearest l:ℝ) - 1/2 ≤ π/(2*angle l) := by
    apply sub_le_iff_le_add.mpr; exact Nat.floor_le (by positivity)
  have hi : π/(2*angle l) ≤ (nearest l:ℝ) + 1/2 := by
    have h : π/(2*angle l)+1/2 < (nearest l:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [h]
  rw [le_div_iff₀ (by positivity)] at lo
  rw [div_le_iff₀ (by positivity)] at hi
  constructor <;> linarith only [lo,hi]

theorem peak_time : Tendsto (fun l => nearest l*angle l) (𝓝[>] 0) (𝓝 (π/2)) := by
  have b := (angle_at_zero.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))).div_const 2
  rw [zero_div] at b
  have lo := tendsto_const_nhds (x:=π/2) |>.sub b
  have hi := tendsto_const_nhds (x:=π/2) |>.add b
  rw [sub_zero] at lo; rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [self_mem_nhdsWithin] with l hl; exact (rounding hl).1
  · filter_upwards [self_mem_nhdsWithin] with l hl; exact (rounding hl).2

theorem saturation : Tendsto (fun l => pulse l (nearest l)) (𝓝[>] 0) (𝓝 1) := by
  have h := (Real.continuous_sin.continuousAt.tendsto.comp peak_time).pow 2
  rw [Real.sin_pi_div_two,one_pow] at h; exact h

theorem pulse_scale : Tendsto (fun l : ℝ => nearest l*l) (𝓝[>] 0) (𝓝 (π/4)) := by
  have h := peak_time.div small_angle (by norm_num)
  rw [show π/2/2 = π/4 by ring] at h
  apply h.congr'; filter_upwards [self_mem_nhdsWithin] with l hl
  change 0 < l at hl; have a := angle_pos hl
  change nearest l*angle l/(angle l/l) = _; field_simp

/-- Even an arbitrary fixed coefficient cannot pay for a linear number
of pulses times the one-pulse quadratic error. -/
theorem no_linear_train (C : ℝ) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), C*nearest l*l^2 < pulse l (nearest l) := by
  have id : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have z := (pulse_scale.mul id).const_mul C
  rw [mul_zero,mul_zero] at z
  filter_upwards [z.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    saturation.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with l hl hr
  rw [show C*nearest l*l^2 = C*(nearest l*l*l) by ring]; exact hl.trans hr

#print axioms saturation
#print axioms pulse_scale
#print axioms no_linear_train
end Flag
end RTwo
