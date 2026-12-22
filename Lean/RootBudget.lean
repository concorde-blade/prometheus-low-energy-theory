module

public import LocalKernel

public section
namespace ROne

/-- An explicit (not optimized) summation constant. t is the *loss* in
root-exponential rate. No graph diameter or coupling enters it. -/
noncomputable def budget (d : ℕ) (t : ℝ) : ℝ :=
  2 * (Real.exp t * ((2*(d+2)).factorial : ℝ) / t^(2*(d+2)))

theorem budget_pos (d : ℕ) {t : ℝ} (ht : 0 < t) : 0 < budget d t := by
  unfold budget
  have : (0 : ℝ) < ((2*(d+2)).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  positivity

private theorem decay (d h : ℕ) {t : ℝ} (ht : 0 < t) :
    ((h:ℝ)+1)^d * Real.exp (-(t * Real.sqrt h)) ≤
      (Real.exp t * ((2*(d+2)).factorial : ℝ) / t^(2*(d+2))) / ((h:ℝ)+1)^2 := by
  have he := (rootWeight t ht.le).sub h 1
  change Real.exp (t * Real.sqrt (↑(h+1 : ℕ))) ≤
    Real.exp (t * Real.sqrt h) * Real.exp (t * Real.sqrt (↑(1:ℕ))) at he
  rw [Nat.cast_add, Nat.cast_one, Real.sqrt_one, mul_one] at he
  have e := (Real.pow_div_factorial_le_exp (t*Real.sqrt ((h:ℝ)+1)) (by positivity)
    (2*(d+2))).trans he
  rw [mul_pow, pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity)] at e
  have hf : (0 : ℝ) < ((2*(d+2)).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ hf, pow_add] at e
  rw [Real.exp_neg]
  field_simp
  exact le_trans (le_of_eq (by ring)) (e.trans (le_of_eq (by ring)))

private theorem inv_step (h : ℕ) :
    1 / ((h:ℝ)+1)^2 ≤ 2 * (1/((h:ℝ)+1) - 1/((h:ℝ)+1+1)) := by
  field_simp
  linarith [show 0 ≤ (h:ℝ) by positivity]

theorem tail_price (d h : ℕ) {t : ℝ} (ht : 0 < t) :
    ((h:ℝ)+1)^d * Real.exp (-(t * Real.sqrt h)) ≤
      budget d t * (1/((h:ℝ)+1) - 1/((h:ℝ)+1+1)) := by
  apply (decay d h ht).trans
  have b := budget_pos d ht
  unfold budget at *
  rw [div_eq_mul_one_div, mul_assoc, mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (inv_step h) (by linarith)

/-- The cutoff H is arbitrary, in particular it may depend on the volume. -/
theorem sum_price (d H : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑ h ∈ Finset.range H, ((h:ℝ)+1)^d * Real.exp (-(t * Real.sqrt h))) ≤ budget d t := by
  let u : ℕ → ℝ := fun h => -(1/((h:ℝ)+1))
  calc
    _ ≤ ∑ h ∈ Finset.range H, budget d t * (u (h+1) - u h) := by
      refine Finset.sum_le_sum (fun h _ => ?_)
      simpa only [u, Nat.cast_add, Nat.cast_one, neg_sub_neg] using tail_price d h ht
    _ = budget d t * (u H - u 0) := by rw [← Finset.mul_sum, Finset.sum_range_sub]
    _ ≤ budget d t := by
      apply mul_le_of_le_one_right (budget_pos d ht).le
      simp only [u, Nat.cast_zero, zero_add, div_one]
      linarith [show 0 ≤ 1/((H:ℝ)+1) by positivity]

/-- The same constant also certifies the infinite positive series. -/
theorem root_summable (d : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun h : ℕ => ((h:ℝ)+1)^d * Real.exp (-(t * Real.sqrt h))) := by
  exact summable_of_sum_range_le (fun _ => by positivity) (sum_price d · ht)

#print axioms sum_price
#print axioms root_summable
end ROne
