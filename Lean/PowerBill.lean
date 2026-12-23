module

public import AverageCost

public section
namespace RTwo
namespace Ramp

/-- A dimension-free majorant for separated terms of a divided difference. -/
@[expose] noncomputable def price (n : ℕ) := 1/((n:ℝ)+1)

theorem price_pos (n : ℕ) : 0 < price n := by unfold price; positivity

theorem one_factor {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (n : ℕ) :
    (1-x)*x^n ≤ price n := by
  have s : (((n:ℝ)+1) * x^n) ≤ ∑ i ∈ Finset.range (n+1), x^i := by
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using
      (Finset.sum_le_sum (s:=Finset.range (n+1)) (f:=fun _ => x^n) (g:=fun i => x^i)
        (fun i hi => pow_le_pow_of_le_one hx hu (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
  rw [price,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right s (sub_nonneg.mpr hu),geom_sum_mul x (n+1),pow_nonneg hx (n+1)]

theorem two_factors {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (n : ℕ) :
    (1-x)^2*x^n ≤ 4 * price n ^ 2 := by
  have t : price (n/2) ≤ 2 * price n := by
    unfold price; rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have a : (n:ℝ) ≤ 2 * ((n/2:ℕ):ℝ)+1 := by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
    linarith only [a]
  have a := (one_factor hx hu (n/2)).trans t
  calc
    _ ≤ (1-x)^2 * x^(n/2+n/2) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hx hu (by omega)) (sq_nonneg _)
    _ = ((1-x)*x^(n/2))^2 := by rw [mul_pow,pow_add,sq (x^(n/2))]
    _ ≤ (2 * price n)^2 := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hu) (pow_nonneg hx _)) a 2
    _ = _ := by ring

theorem price_sum (n : ℕ) : (∑ i ∈ Finset.range n, price i ^ 2) ≤ 2 := by
  have cost (i : ℕ) : price i ^ 2 ≤ 2 * (price i - price (i+1)) := by
    unfold price; push_cast
    field_simp; linarith only [Nat.cast_nonneg (α:=ℝ) i]
  apply (Finset.sum_le_sum (s:=Finset.range n) (fun i _ => cost i)).trans
  rw [← Finset.mul_sum,Finset.sum_range_sub']
  have zero : price 0 = 1 := by simp [price]
  linarith only [price_pos n,zero]

#print axioms one_factor
#print axioms two_factors
#print axioms price_sum
end Ramp
end RTwo
