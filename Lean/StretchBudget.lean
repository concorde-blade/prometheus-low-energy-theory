module

public import LocalDrift

public section
namespace RTwo
namespace Relay
open ROne

@[expose] noncomputable def decay (n : ℕ) := Real.exp (-((1/2:ℝ) * stretch n))
@[expose] noncomputable def tailConstant (p : ℕ) :=
  Real.exp (1/2) * ((32*(p+2)).factorial:ℝ) / (1/2:ℝ)^(32*(p+2))

theorem tailConstant_pos (p : ℕ) : 0 < tailConstant p := by
  have : (0:ℝ) < ((32*(p+2)).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  unfold tailConstant; positivity

set_option maxHeartbeats 450000 in
theorem decay_bound (n p : ℕ) : ((n:ℝ)+1)^p * decay n ≤ tailConstant p / ((n:ℝ)+1)^2 := by
  have st := stretch_add (Nat.cast_nonneg n) zero_le_one
  rw [show stretch 1 = 1 by simp [stretch]] at st
  have he : Real.exp (1/2 * stretch ((n:ℝ)+1)) ≤ Real.exp (1/2 * stretch n)*Real.exp (1/2) := by
    rw [← Real.exp_add,Real.exp_le_exp]; linarith only [st]
  have e := (Real.pow_div_factorial_le_exp (1/2 * stretch ((n:ℝ)+1)) (by unfold stretch; positivity)
    (32*(p+2))).trans he
  rw [mul_pow,pow_mul (stretch _),power_back (by positivity)] at e
  have hf : (0:ℝ) < ((32*(p+2)).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ hf,pow_add] at e
  unfold decay tailConstant; rw [Real.exp_neg]; field_simp
  exact le_trans (le_of_eq (by ring)) (e.trans (le_of_eq (by ring)))

theorem summation (p N : ℕ) :
    (∑ n ∈ Finset.range N, ((n:ℝ)+1)^p * decay n) ≤ 2 * tailConstant p := by
  let u := fun n : ℕ => -(1/((n:ℝ)+1))
  have b := tailConstant_pos p
  calc
    _ ≤ ∑ n ∈ Finset.range N, 2*tailConstant p * (u (n+1) - u n) := by
      apply Finset.sum_le_sum; intro n _; apply (decay_bound n p).trans
      have h : 1/((n:ℝ)+1)^2 ≤ 2*(u (n+1) - u n) := by
        simp only [u,Nat.cast_add,Nat.cast_one,neg_sub_neg]; field_simp
        linarith [show (0:ℝ) ≤ n by positivity]
      exact (show tailConstant p / ((n:ℝ)+1)^2 = tailConstant p*(1/((n:ℝ)+1)^2) by ring).le.trans
        ((mul_le_mul_of_nonneg_left h b.le).trans_eq (by ring))
    _ = 2*tailConstant p * (u N - u 0) := by rw [← Finset.mul_sum, Finset.sum_range_sub]
    _ ≤ _ := by
      apply mul_le_of_le_one_right (by positivity)
      simp only [u,Nat.cast_zero,zero_add,div_one]
      linarith [show 0 ≤ 1/((N:ℝ)+1) by positivity]

@[expose] noncomputable def quarter := slow (1/4) (by norm_num)
@[expose] noncomputable def baseWeight (r : ℕ) := Real.exp (1/2 * stretch ((r:ℝ)+1))

theorem quarter_bound (r n : ℕ) : quarter.val ((r+(n+1))+(r+(n+1))) / cruise.val n ≤
    baseWeight r * decay n := by
  rw [cruise_val]
  change Real.exp (1/4 * stretch (↑((r+(n+1))+(r+(n+1)) : ℕ))) / Real.exp _ ≤ _
  unfold baseWeight decay; rw [← Real.exp_sub,← Real.exp_add,Real.exp_le_exp]
  simp only [Nat.cast_add,Nat.cast_one]
  have h := stretch_add (x:=(r:ℝ)+((n:ℝ)+1)) (y:=(r:ℝ)+((n:ℝ)+1)) (by positivity) (by positivity)
  have k := stretch_add (x:=(r:ℝ)+1) (y:=(n:ℝ)) (by positivity) (by positivity)
  rw [show (r:ℝ)+1+n = r+(n+1:ℝ) by ring] at k
  linarith only [h,k]

#print axioms summation
#print axioms quarter_bound
end Relay
end RTwo
