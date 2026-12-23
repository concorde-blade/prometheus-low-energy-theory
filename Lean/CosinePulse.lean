module

public import SampledModel

public section
namespace RTwo

/-- A finite symmetric three-point average at frequency step pitch i.
The sum of the radii is strictly less than 1/8. -/
@[expose] noncomputable def pitch (i : ℕ) : ℝ := 1/(8*((i:ℝ)+1)*(i+2))
@[expose] noncomputable def widthUsed (n : ℕ) : ℝ := 1/8 - 1/(8*((n:ℝ)+1))
@[expose] noncomputable def gate (i : ℕ) (s : ℝ) := (1 + Real.cos (s*pitch i))/2
@[expose] noncomputable def pulse (n : ℕ) (s : ℝ) := ∏ i ∈ Finset.range n, gate i s

theorem pitch_pos (i : ℕ) : 0 < pitch i := by unfold pitch; positivity

theorem width_zero : widthUsed 0 = 0 := by norm_num [widthUsed]

theorem width_step (i : ℕ) : widthUsed (i+1) = widthUsed i + pitch i := by
  unfold widthUsed pitch; rw [Nat.cast_add,Nat.cast_one,show (i:ℝ)+1+1 = (i:ℝ)+2 by ring]
  field_simp; ring

theorem width_nonneg (i : ℕ) : 0 ≤ widthUsed i := by
  induction i with
  | zero => rw [width_zero]
  | succ i ih => rw [width_step]; exact add_nonneg ih (pitch_pos i).le

theorem width_small (i : ℕ) : widthUsed i < 1/8 := sub_lt_self _ (by positivity)

theorem pitch_small (i : ℕ) : pitch i < 1/8 := by
  have h := width_small (i+1); rw [width_step] at h; linarith only [h,width_nonneg i]

theorem gate_nonneg (i : ℕ) (s : ℝ) : 0 ≤ gate i s := by
  unfold gate; linarith only [Real.neg_one_le_cos (s*pitch i)]

theorem gate_small (i : ℕ) (s : ℝ) : gate i s ≤ 1 := by
  unfold gate; linarith only [Real.cos_le_one (s*pitch i)]

theorem pulse_nonneg (n : ℕ) (s : ℝ) : 0 ≤ pulse n s :=
  Finset.prod_nonneg (fun i _ => gate_nonneg i s)

theorem pulse_small (n : ℕ) (s : ℝ) : pulse n s ≤ 1 :=
  by
    induction n with
    | zero => simp [pulse]
    | succ i ih =>
      unfold pulse; rw [Finset.prod_range_succ]
      exact (mul_le_of_le_one_right (pulse_nonneg i s) (gate_small i s)).trans ih

theorem pulse_zero (s : ℝ) : pulse 0 s = 1 := by simp [pulse]

theorem pulse_succ (n : ℕ) (s : ℝ) : pulse (n+1) s = pulse n s * gate n s :=
  Finset.prod_range_succ _ _

theorem pulse_even (n : ℕ) (s : ℝ) : pulse n (-s) = pulse n s := by
  simp only [pulse,gate,neg_mul,Real.cos_neg]

theorem pulse_decreasing (s : ℝ) : Antitone (fun n => pulse n s) := by
  apply antitone_nat_of_succ_le; intro i
  rw [pulse_succ]; exact mul_le_of_le_one_right (pulse_nonneg _ _) (gate_small _ _)

theorem phase_size (x : ℝ) : ‖(x:ℂ)*Complex.I‖ = |x| := by
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem gate_error (i : ℕ) {s : ℝ} (hs : |s| ≤ 1) : 1-gate i s ≤ pitch i := by
  have su : |s*pitch i| ≤ pitch i := by
    rw [abs_mul,abs_of_pos (pitch_pos i)]; exact mul_le_of_le_one_left (pitch_pos i).le hs
  have h : ‖((s*pitch i:ℝ):ℂ)*Complex.I‖ ≤ 1 := by
    rw [phase_size]; exact su.trans ((pitch_small i).le.trans (by norm_num))
  have b := (Complex.abs_re_le_norm _).trans (Complex.norm_exp_sub_one_le h)
  rw [Complex.sub_re,Complex.exp_ofReal_mul_I_re,Complex.one_re,phase_size] at b
  unfold gate; linarith only [su,(abs_le.mp b).1]

theorem pulse_error (n : ℕ) {s : ℝ} (hs : |s| ≤ 1) : 1-pulse n s ≤ widthUsed n := by
  induction n with
  | zero => rw [width_zero,pulse_zero,sub_self]
  | succ i ih =>
    rw [width_step,pulse_succ]
    have h := mul_le_of_le_one_left (sub_nonneg.mpr (gate_small i s)) (pulse_small i s)
    linarith only [h,ih,gate_error i hs]

theorem pulse_lower (n : ℕ) {s : ℝ} (hs : |s| ≤ 1) : 1/2 ≤ pulse n s := by
  linarith only [pulse_error n hs,width_small n]

#print axioms width_step
#print axioms pulse_lower
end RTwo
