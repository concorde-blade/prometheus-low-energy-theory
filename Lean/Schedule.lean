module

public import LocalKernel

public section
namespace ROne

/-- An alternative choice of initial scales for S16. The ratio 16384 stays
fixed. We set b=m and R₀=4m⁴, with m a sufficiently large integer. -/
structure Schedule (C : ℝ) (a : ℕ) (rate : ℝ) where
  b : ℝ
  R : ℝ
  hc : 0 ≤ C
  hr : 0 < R
  multiple : ∃ n : ℕ, R = 4*(n:ℝ)
  hb : 1 ≤ b
  fit : 12*b ≤ rate * Real.sqrt R
  grow : (16384:ℝ)^a ≤ Real.exp (b/4)
  start : 2*C*R^a * (4^(2*a) * ((2*a).factorial:ℝ)) ≤ Real.exp (b/4)

namespace Schedule
variable {C rate : ℝ} {a : ℕ}

private theorem initial_budget {b : ℝ} (hb : 0 < b)
    (hm : (2*C*4^a * (4^(2*a) * ((2*a).factorial:ℝ))) *
      (4^(4*a+1) * ((4*a+1).factorial:ℝ)) ≤ b) :
    2*C*(4*b^4)^a * (4^(2*a) * ((2*a).factorial:ℝ)) ≤ Real.exp (b/4) := by
  apply le_trans _ (Real.pow_div_factorial_le_exp _ (by positivity) (4*a+1))
  have hf : (0:ℝ) < ((4*a+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [mul_pow, ← pow_mul, div_pow, le_div_iff₀ hf, le_div_iff₀ (by positivity), pow_succ b]
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (pow_nonneg hb.le (4*a)))
  exact le_of_eq (by ring)

/-- Existence, rather than assuming simultaneous infinitely many smallness
conditions on the radii, the exponent, or the initial decay rate. -/
theorem exists_schedule (hc : 0 ≤ C) (a : ℕ) (ht : 0 < rate) : Nonempty (Schedule C a rate) := by
  let B : ℝ := (2*C*4^a * (4^(2*a) * ((2*a).factorial:ℝ))) *
    (4^(4*a+1) * ((4*a+1).factorial:ℝ))
  obtain ⟨m, h⟩ := exists_nat_ge (max (max 1 (6/rate)) (max (4*16384^a) B))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₁
  obtain ⟨h₅,h₆⟩ := max_le_iff.mp h₂
  have hm : 0 < (m:ℝ) := zero_lt_one.trans_le h₃
  refine ⟨⟨(m:ℝ), 4*(m:ℝ)^4, hc, by positivity, ⟨m^4, by push_cast; rfl⟩, h₃, ?_, ?_,
    initial_budget hm h₆⟩⟩
  · rw [show 4*(m:ℝ)^4 = (2*(m:ℝ)^2)^2 by ring, Real.sqrt_sq (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mp h₄) hm.le]
  · apply le_trans _ (Real.add_one_le_exp _); linarith only [h₅]

variable (z : Schedule C a rate)
@[expose] noncomputable def radius (n : ℕ) := z.R * 16384^n
@[expose] noncomputable def u (n : ℕ) := z.b * (3/2)^n

theorem radius_pos (n : ℕ) : 0 < z.radius n := mul_pos z.hr (by positivity)
theorem u_ge (n : ℕ) : z.b ≤ z.u n := le_mul_of_one_le_right (zero_le_one.trans z.hb)
  (one_le_pow₀ (by norm_num))
theorem one (n : ℕ) : 1 ≤ z.u n := z.hb.trans (z.u_ge n)
theorem u_pos (n : ℕ) : 0 < z.u n := zero_lt_one.trans_le (z.one n)
theorem u_succ (n : ℕ) : z.u (n+1) = z.u n * (3/2) := by rw [u, pow_succ, ← mul_assoc]; rfl
theorem r_succ (n : ℕ) : z.radius (n+1) = z.radius n * 16384 := by
  rw [radius, pow_succ, ← mul_assoc]; rfl

private theorem pay_s {s : ℝ} (hs : 1 ≤ s) :
    s^a ≤ (4^(2*a) * ((2*a).factorial:ℝ)) * Real.exp (Real.sqrt s/4) := by
  have hf : (0:ℝ) < ((2*a).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have e := Real.pow_div_factorial_le_exp (Real.sqrt s/4) (by positivity) (2*a)
  rw [div_pow, pow_mul (Real.sqrt _), Real.sq_sqrt (zero_le_one.trans hs), div_le_iff₀ hf, div_le_iff₀ (by positivity)] at e
  exact e.trans (le_of_eq (by ring))

/-- One inequality pays both the small step (s=1) and every moving tail. -/
theorem pay (n : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    2*C*(z.radius n*s)^a ≤ Real.exp (z.u n * Real.sqrt s / 2) := by
  have hsq := Real.one_le_sqrt.mpr hs
  have hp := z.hc
  induction n with
  | zero =>
    simp only [radius, u, pow_zero, mul_one]
    calc
      _ = 2*C*z.R^a * s^a := by rw [mul_pow]; ring
      _ ≤ 2*C*z.R^a * ((4^(2*a) * ((2*a).factorial:ℝ)) * Real.exp (Real.sqrt s/4)) :=
        mul_le_mul_of_nonneg_left (pay_s hs) (by have := z.hr; positivity)
      _ ≤ Real.exp (z.b/4) * Real.exp (Real.sqrt s/4) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right z.start (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith only [le_mul_of_one_le_right (zero_le_one.trans z.hb) hsq,
          le_mul_of_one_le_left (Real.sqrt_nonneg s) z.hb]
  | succ n ih =>
    rw [z.r_succ, z.u_succ, mul_right_comm (z.radius n), mul_pow, ← mul_assoc]
    apply le_trans (mul_le_mul ih z.grow (by positivity) (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [(z.u_ge n).trans (le_mul_of_one_le_right (z.u_pos n).le hsq)]

theorem pay_one (n : ℕ) : 2*C*(z.radius n)^a ≤ Real.exp (z.u n / 2) := by
  simpa using z.pay n (le_refl 1)

#print axioms exists_schedule
#print axioms pay
end Schedule
end ROne
