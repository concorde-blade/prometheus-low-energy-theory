module

public import GridSymbol

public section
namespace RTwo
namespace PulseGrid

/-- Small frequencies are separated quantitatively from a period of the grid. -/
theorem phase_lower {x : ℝ} (h : |x| ≤ 1/2) : |x|/2 ≤ ‖phase x - 1‖ := by
  have a := Complex.norm_exp_sub_one_sub_id_le (show ‖(x:ℂ)*Complex.I‖ ≤ 1 by
    rw [phase_size]; exact h.trans (by norm_num))
  rw [phase_size,← phase] at a
  have b := norm_sub_norm_le ((x:ℂ)*Complex.I) (phase x - 1)
  rw [norm_sub_rev ((x:ℂ)*Complex.I),phase_size] at b
  nlinarith only [b,a,h,abs_nonneg x]

@[expose] noncomputable def lineSum (m : ℕ) (x : ℝ) := ∑ j ∈ Finset.range m, phase x ^ j

theorem phase_nat (j : ℕ) (y : ℝ) : phase y ^ j = phase (j*y) := by
  rw [phase,← Complex.exp_natCast_mul,phase,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]

theorem line_cancel (m : ℕ) (y : ℝ) : ‖lineSum m y‖ * ‖phase y - 1‖ ≤ 2 := by
  rw [← norm_mul,lineSum,geom_sum_mul]
  apply (norm_sub_le _ _).trans; rw [norm_pow,phase_norm,one_pow,norm_one]; norm_num

theorem line_bound {n : ℕ} (hn : 0 < n) (m : ℕ) {x : ℝ} (hx : 1/4 ≤ |x|) (hs : |x| ≤ (n:ℝ)/2) :
    ‖lineSum m (x/n)‖ ≤ 16*n := by
  have np : (0:ℝ) < n := by positivity
  have h : |x/n| ≤ 1/2 := by
    rw [abs_div,abs_of_pos np,div_le_iff₀ np]; linarith only [hs]
  have a := phase_lower h
  rw [abs_div,abs_of_pos np,div_right_comm,div_le_iff₀ np] at a
  have b : 1/8 ≤ ‖phase (x/n) - 1‖ * n := by linarith only [hx,a]
  have c := mul_le_mul_of_nonneg_left b (norm_nonneg (lineSum m (x/n)))
  have d := mul_le_mul_of_nonneg_right (line_cancel m (x/n)) np.le
  linarith only [c,d]

theorem fejer_identity (n : ℕ) (x : ℝ) : raw n 0 x =
    lineSum (length n) (x/n) * lineSum (length n) (-x/n) := by
  rw [raw,lineSum,lineSum,Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [pulse_zero,Complex.ofReal_one,one_mul,phase_nat,phase_nat,← phase_add,gap]
  congr 1; ring

theorem fejer_bound {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 1/4 ≤ |x|) (hs : |x| ≤ (n:ℝ)/2) :
    ‖raw n 0 x‖ ≤ 256*(n:ℝ)^2 := by
  rw [fejer_identity,norm_mul]
  have z := line_bound hn (length n) (x:=-x) (by rwa [abs_neg]) (by rwa [abs_neg])
  exact (mul_le_mul (line_bound hn _ hx hs) z (norm_nonneg _) (by positivity)).trans_eq (by ring)

#print axioms phase_lower
#print axioms fejer_identity
#print axioms fejer_bound
end PulseGrid
end RTwo
