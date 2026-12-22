module

public import MovingTail
public import Limits

public section
namespace ROne.Schedule
variable {C rate : ℝ} {a : ℕ} {z : Schedule C a rate}
    {δ : ℝ} {ε : ℕ → ℝ} {T : ℕ → ℝ → ℝ}

/-- S17, with r representing the scale multiplier of a stretched-exponential
weight, e.g. r=16384^ξ. This is uniform in system size. -/
theorem weight_summable (z : Schedule C a rate) (j : ℕ) (c r : ℝ) (hr : 0 ≤ r) (hr' : r < 3/2) :
    Summable (fun n => (z.radius n)^j * Real.exp (c*r^n) * Real.exp (-z.u n)) := by
  have h := (Scales.weighted_series ((16384:ℝ)^j) c z.b r (3/2)
    (zero_lt_one.trans_le z.hb) hr hr' (by norm_num)).mul_left (z.R^j)
  apply Summable.of_nonneg_of_le (fun n => by have := z.radius_pos n; positivity) _ h
  intro n
  have a₁ : (16384:ℝ)^j ≤ Real.exp ((16384:ℝ)^j) := by
    linarith only [Real.add_one_le_exp ((16384:ℝ)^j)]
  have a₂ := pow_le_pow_left₀ (by positivity) a₁ n
  rw [← Real.exp_natCast_mul, mul_comm (n:ℝ), ← pow_mul, Nat.mul_comm j n, pow_mul] at a₂
  simp only [radius, u, sub_eq_add_neg, Real.exp_add, mul_pow z.R, ← mul_assoc]
  have := z.hr
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left a₂ (by positivity)) (Real.exp_pos _).le) (Real.exp_pos _).le

/-- S16 now supplies the small factor δ, outside the entire numerical series. -/
theorem weighted (step : OneStep z ε T) (all : ∀ n, Valid z δ ε T n)
    (j : ℕ) (c r : ℝ) (hr : 0 ≤ r) (hr' : r < 3/2) :
    Summable (fun n => (z.radius n)^j * Real.exp (c*r^n) * ε n) ∧
    (∑' n, (z.radius n)^j * Real.exp (c*r^n) * ε n) ≤
      δ * ∑' n, (z.radius n)^j * Real.exp (c*r^n) * Real.exp (-z.u n) := by
  have h := (z.weight_summable j c r hr hr').mul_left δ
  have le (n : ℕ) : (z.radius n)^j * Real.exp (c*r^n) * ε n ≤
      δ*((z.radius n)^j * Real.exp (c*r^n) * Real.exp (-z.u n)) := by
    rw [mul_left_comm δ]
    exact mul_le_mul_of_nonneg_left (all n).size (by have := z.radius_pos n; positivity)
  have sm := Summable.of_nonneg_of_le (fun n => by have := step.pos n; have := z.radius_pos n; positivity)
    le h
  exact ⟨sm, by simpa only [tsum_mul_left] using sm.tsum_le_tsum le h⟩

@[expose] noncomputable def charge (z : Schedule C a rate) (ε : ℕ → ℝ) (n : ℕ) :=
  C*(z.radius n)^a*ε n

@[expose] noncomputable def total (z : Schedule C a rate) :=
  C * ∑' n, (z.radius n)^a * Real.exp (-z.u n)

theorem total_nonneg (z : Schedule C a rate) : 0 ≤ z.total := by
  exact mul_nonneg z.hc (tsum_nonneg (fun n => by have := z.radius_pos n; positivity))

theorem costs (step : OneStep z ε T) (all : ∀ n, Valid z δ ε T n) :
    Summable ε ∧ Summable (z.charge ε) ∧ (∑' n, z.charge ε n) ≤ z.total * δ := by
  have h := weighted step all a 0 1 (by norm_num) (by norm_num)
  have hs := (weighted step all 0 0 1 (by norm_num) (by norm_num)).1
  simp only [zero_mul, Real.exp_zero, pow_zero, mul_one, one_mul] at h hs
  refine ⟨hs, ?_, ?_⟩
  · change Summable (fun n => z.charge ε n)
    simpa only [charge, mul_assoc] using h.1.mul_left C
  · simp only [charge, total, mul_assoc, tsum_mul_left]
    rw [mul_comm _ δ]; exact mul_le_mul_of_nonneg_left h.2 z.hc

theorem exp_linear {x t : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ δ) (h1 : δ ≤ 1) (hx : x ≤ t*δ) :
    Real.exp x ≤ 1 + (t * Real.exp t) * δ := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(t*δ))) (Real.exp_pos (t*δ)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have b := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right ht h1)) (mul_nonneg ht hd)
  apply (Real.exp_le_exp.mpr hx).trans
  linarith only [h,b]

#print axioms weighted
#print axioms costs
end ROne.Schedule
