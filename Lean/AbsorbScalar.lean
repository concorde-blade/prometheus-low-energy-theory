module

public import LastEndpoint

public section
namespace RTwo
namespace Thermal
open ROne Symm Relay SiteReset
variable {β l a c R m y t b E x s : ℝ} {p k N : ℕ}

theorem temp_power (hb : 1 ≤ β) (hl : 0 ≤ l) (lt : l ≤ 1) (hk : p+1 ≤ k) :
    β*l^k*(1+β)^p ≤ 2^p*(β*l)^(p+1) := by
  have b : 0 ≤ β := zero_le_one.trans hb
  have f : 1+β ≤ 2*β := by linarith only [hb]
  calc
    _ ≤ β*l^(p+1)*(2*β)^p := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hl lt hk) b)
      (pow_le_pow_left₀ (by positivity) f _) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow,mul_pow]; ring

/-- A simple coefficient not requiring factorials. Use e^(p y) ≥ y^p
and e^(b y) ≥ 1+b y on different factors. -/
theorem exp_margin (hy : 0 ≤ y) (hb : 0 ≤ b) (he : E ≤ t) (ha : a ≤ t)
    (h : t+p+b ≤ s) :
    b*y^(p+1)*Real.exp (a*y) ≤ Real.exp (s*y)-Real.exp (E*y) := by
  have f : y^p ≤ Real.exp (p*y) := by
    rw [Real.exp_natCast_mul]; exact pow_le_pow_left₀ hy (by linarith only [Real.add_one_le_exp y]) p
  have g : Real.exp (E*y) ≤ Real.exp ((t+p)*y) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (he.trans (le_add_of_nonneg_right (Nat.cast_nonneg p))) hy)
  have v : Real.exp (a*y)*y^p ≤ Real.exp ((t+p)*y) := by
    rw [add_mul,Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hy)) f (by positivity) (by positivity)
  rw [le_sub_iff_add_le]
  apply le_trans _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hy))
  rw [add_mul,Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b*y)) (Real.exp_pos _).le)
  rw [mul_add,mul_one]
  exact add_le_add ((le_of_eq (by ring : b*y^(p+1)*Real.exp (a*y) =
    Real.exp (a*y)*y^p*(b*y))).trans (mul_le_mul_of_nonneg_right v (by positivity))) g

/-- Logarithmic slope from below via log(x/y) ≤ x/y - 1. -/
theorem log_slope (hx : 0 < x) (hy : 0 < y) (h : t*y ≤ y-x) :
    Real.log x + t ≤ Real.log y := by
  have f := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at f
  have d : x / y ≤ 1-t := (div_le_iff₀ hy).mpr (by linarith only [h])
  linarith only [d,f]

#print axioms temp_power
#print axioms exp_margin
#print axioms log_slope
end Thermal
end RTwo
