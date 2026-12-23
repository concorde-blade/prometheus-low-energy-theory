module

public import GridCancellation

public section
namespace RTwo
namespace PulseGrid
open Filter Topology

theorem average_bound {a b c : ℂ} {L : ℝ} (ha : ‖a‖ ≤ L) (hb : ‖b‖ ≤ L) (hc : ‖c‖ ≤ L) :
    ‖a/2 + b/4 + c/4‖ ≤ L := by
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  simp only [norm_div]; norm_num; linarith only [ha,hb,hc]

/-- Three-point averaging can move the argument only by the sum of its steps.
This bound is for every real x, not only for frequencies on a grid. -/
theorem raw_cancel {n : ℕ} (hn : 0 < n) (r : ℕ) (x : ℝ)
    (hx : 1/4 + widthUsed r ≤ |x|) (hs : |x| + widthUsed r ≤ (n:ℝ)/2) :
    ‖raw n r x‖ ≤ 256*(n:ℝ)^2 := by
  induction r generalizing x with
  | zero => rw [width_zero,add_zero] at hx hs; exact fejer_bound hn hx hs
  | succ r ih =>
    rw [width_step] at hx hs
    have p := pitch_pos r
    have g (y : ℝ) (hy : |y| = pitch r) : ‖raw n r (x+y)‖ ≤ 256*(n:ℝ)^2 := by
      have low := abs_sub (x+y) y
      rw [add_sub_cancel_right,hy] at low
      exact ih _ (by linarith only [hx,low]) (by linarith only [hs,abs_add_le x y,hy])
    rw [raw_step,sub_eq_add_neg]
    exact average_bound (ih _ (by linarith only [hx,p]) (by linarith only [hs,p]))
      (g _ (abs_of_pos p)) (g _ (by rw [abs_neg,abs_of_pos p]))

theorem off_band {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 3/8 ≤ |x|) (hs : 2*|x|+1 ≤ n) :
    ‖(mesh n).symbol x‖ ≤ 512/(n:ℝ) := by
  have a := width_small (4*n)
  have b := raw_cancel hn (4*n) x (by linarith only [hx,a]) (by linarith only [hs,a])
  rw [symbol_eq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mass_pos hn),
    div_le_div_iff₀ (mass_pos hn) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) n),mass_bound hn]

theorem strict_limit {x : ℝ} (hx : 3/8 ≤ |x|) :
    Tendsto (fun n => (mesh n).symbol x) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (tendsto_const_div_atTop_nhds_zero_nat (512:ℝ))
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*|x|+1))] with n hn h
  exact off_band hn hx h

#print axioms raw_cancel
#print axioms off_band
#print axioms strict_limit
end PulseGrid
end RTwo
