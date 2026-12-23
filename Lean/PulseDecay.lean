module

public import CosinePulse

public section
namespace RTwo

@[expose] noncomputable def pulseRate := (1-Real.cos (1/160))/4

theorem pulseRate_pos : 0 < pulseRate := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (show (0:ℝ) ≤ 0 from le_rfl)
    (by linarith only [Real.two_le_pi] : (1:ℝ)/160 ≤ Real.pi) (by norm_num)
  rw [Real.cos_zero] at h; unfold pulseRate; linarith only [h]

/-- At least ceil(sqrt |s|) consecutive factors have a uniform contraction.
No integration by parts or assumed Fourier decay estimate is used. -/
theorem pitch_interval {s : ℝ} (hs : 1 ≤ |s|) {i : ℕ}
    (lo : ⌈Real.sqrt |s|⌉₊ ≤ i) (hi : i < 2*⌈Real.sqrt |s|⌉₊) :
    1/160 ≤ |s*pitch i| ∧ |s*pitch i| ≤ 1/8 := by
  have h1 : 1 ≤ Real.sqrt |s| := by simpa using Real.sqrt_le_sqrt hs
  have h2 : Real.sqrt |s| ≤ i := (Nat.le_ceil _).trans (Nat.cast_le.mpr lo)
  have h3 : (i:ℝ)+1 ≤ 2*(⌈Real.sqrt |s|⌉₊:ℝ) := by exact_mod_cast hi
  have h4 := Nat.ceil_lt_add_one (Real.sqrt_nonneg |s|)
  have p := Real.sqrt_nonneg |s|
  have b := mul_le_mul (show (i:ℝ)+1 ≤ 4*Real.sqrt |s| by linarith only [h1,h3,h4])
    (show (i:ℝ)+2 ≤ 5*Real.sqrt |s| by linarith only [h1,h3,h4]) (by positivity) (by positivity)
  have a := mul_le_mul (show Real.sqrt |s| ≤ (i:ℝ)+1 by linarith only [h2])
    (show Real.sqrt |s| ≤ (i:ℝ)+2 by linarith only [h2]) p (by positivity)
  rw [abs_mul,abs_of_pos (pitch_pos i),pitch,mul_one_div]
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith only [b,Real.sq_sqrt (abs_nonneg s)]
  · rw [div_le_iff₀ (by positivity)]; linarith only [a,Real.sq_sqrt (abs_nonneg s)]

theorem gate_drop {s : ℝ} (hs : 1 ≤ |s|) {i : ℕ}
    (lo : ⌈Real.sqrt |s|⌉₊ ≤ i) (hi : i < 2*⌈Real.sqrt |s|⌉₊) :
    gate i s ≤ Real.exp (-(2*pulseRate)) := by
  obtain ⟨a,b⟩ := pitch_interval hs lo hi
  have z := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 1/160)
    (b.trans (by linarith only [Real.two_le_pi])) a
  rw [Real.cos_abs] at z
  apply le_trans _ (Real.add_one_le_exp _); unfold gate pulseRate; linarith only [z]

theorem pulse_block {s : ℝ} (hs : 1 ≤ |s|) (r : ℕ) (h : r ≤ ⌈Real.sqrt |s|⌉₊) :
    pulse (⌈Real.sqrt |s|⌉₊+r) s ≤ (Real.exp (-(2*pulseRate)))^r := by
  induction r with
  | zero => rw [pow_zero]; exact pulse_small _ _
  | succ r ih =>
    rw [← Nat.add_assoc,pulse_succ,pow_succ]
    exact mul_le_mul (ih (by omega)) (gate_drop hs (by omega) (by omega))
      (gate_nonneg _ _) (by positivity)

theorem pulse_tail {s : ℝ} {n : ℕ} (bound : |s| ≤ 2*n) :
    pulse (4*n) s ≤ Real.exp (2*pulseRate) * Real.exp (-(2*pulseRate*Real.sqrt |s|)) := by
  have hp := pulseRate_pos
  rcases le_total |s| 1 with hs | hs
  · apply (pulse_small _ _).trans; rw [← Real.exp_add]; apply Real.one_le_exp_iff.mpr
    have a : Real.sqrt |s| ≤ 1 := by simpa using Real.sqrt_le_sqrt hs
    linarith only [mul_le_mul_of_nonneg_left a hp.le]
  · have hn : 1 ≤ (n:ℝ) * 2 := by linarith only [bound,hs]
    have hi : ⌈Real.sqrt |s|⌉₊ ≤ 2*n := by
      rw [Nat.ceil_le,Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_le_iff]
      exact ⟨by positivity, bound.trans (by nlinarith only [hn])⟩
    have h := pulse_block hs _ le_rfl
    rw [← Real.exp_natCast_mul] at h
    apply (pulse_decreasing s (by omega : ⌈Real.sqrt |s|⌉₊ + ⌈Real.sqrt |s|⌉₊ ≤ 4*n)).trans
    apply h.trans; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    linarith only [hp,mul_le_mul_of_nonneg_left (Nat.le_ceil (Real.sqrt |s|)) hp.le]

#print axioms pitch_interval
#print axioms pulse_tail
end RTwo
