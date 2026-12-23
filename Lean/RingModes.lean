module

public import TriadContrast
public import Mathlib.Data.ZMod.Basic

public section
namespace RTwo
namespace SpinRing
open Real Filter Topology
variable {N : ℕ} [NeZero N]

@[expose] noncomputable def momentum (j : ZMod N) := 2 * π * (j.val : ℝ) / N
@[expose] noncomputable def chi (j : ZMod N) := phase (momentum j)
@[expose] noncomputable def freq (l : ℝ) (j : ZMod N) := l * (1 - cos (momentum j))

omit [NeZero N] in
theorem chi_zero : chi (0 : ZMod N) = 1 := by simp [chi,momentum,phase_zero]

theorem chi_add (i j : ZMod N) : chi (i+j) = chi i * chi j := by
  let q := (i.val + j.val) / N
  have pos : (N:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have id : ((i+j).val:ℝ) + N * (q:ℝ) = i.val + (j.val:ℝ) := by
    rw [ZMod.val_add]; exact_mod_cast Nat.mod_add_div (i.val+j.val) N
  have a : momentum (i+j) + q*(2*π) = momentum i + momentum j := by
    unfold momentum; field_simp; linear_combination id
  have p : phase (q*(2*π)) = 1 := by
    rw [phase,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,Complex.exp_natCast_mul]
    push_cast; rw [Complex.exp_two_pi_mul_I,one_pow]
  rw [chi,chi,chi,← phase_add,← a,phase_add,p,mul_one]

theorem chi_neg (j : ZMod N) : chi (-j) = star (chi j) := by
  have h : chi (-j) * chi j = 1 := by rw [← chi_add,neg_add_cancel,chi_zero]
  have q : star (chi j) * chi j = 1 := by rw [chi,← phase_neg,← phase_add,neg_add_cancel,phase_zero]
  exact mul_right_cancel₀ (right_ne_zero_of_mul (h.trans_ne one_ne_zero)) (h.trans q.symm)

theorem chi_pair (j : ZMod N) : chi j + chi (-j) = (↑(2*cos (momentum j) : ℝ) : ℂ) := by
  rw [chi_neg,chi,phase,Complex.star_def,Complex.add_conj,Complex.exp_ofReal_mul_I_re]

theorem momentum_range {j : ZMod N} (nj : j ≠ 0) : 0 < momentum j ∧ momentum j < 2*π := by
  have hj : 0 < j.val := Nat.pos_of_ne_zero (fun e => nj (ZMod.val_injective N (e.trans ZMod.val_zero.symm)))
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  unfold momentum; refine ⟨by positivity,?_⟩
  rw [div_lt_iff₀ hn]; exact mul_lt_mul_of_pos_left (by exact_mod_cast ZMod.val_lt j) (by positivity)

theorem strict_cos {j : ZMod N} (nj : j ≠ 0) : cos (momentum j) < 1 := by
  obtain ⟨p,q⟩ := momentum_range nj
  by_cases h : momentum j ≤ π
  · simpa using cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) h p
  · have s := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0)
      (show 2*π - momentum j ≤ π by linarith only [h]) (sub_pos.mpr q)
    rwa [cos_two_pi_sub,cos_zero] at s

set_option maxHeartbeats 1000000 in
theorem orthogonal (j : ZMod N) : (∑ k : ZMod N, chi (k*j)) = if j = 0 then (N:ℂ) else 0 := by
  by_cases e : j = 0
  · simp [e,chi_zero,ZMod.card]
  rw [ite_eq_right e]
  have ne : chi j ≠ 1 := by
    intro h; have r := congrArg Complex.re h
    rw [chi,phase,Complex.exp_ofReal_mul_I_re,Complex.one_re] at r
    exact (strict_cos e).ne r
  have h : (∑ k : ZMod N, chi (k*j)) * chi j = ∑ k : ZMod N, chi (k*j) := by
    rw [Finset.sum_mul]; apply Fintype.sum_equiv (Equiv.addRight 1); intro k
    rw [show Equiv.addRight (1:ZMod N) k = k+1 from rfl,add_mul,one_mul,chi_add]
  exact (mul_eq_zero.mp (show (∑ k : ZMod N, chi (k*j)) * (chi j - 1) = 0 by rw [mul_sub,h,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr ne)

omit [NeZero N] in
theorem band {l : ℝ} (hl : 0 ≤ l) (j : ZMod N) : 0 ≤ freq l j ∧ freq l j ≤ 2*l := by
  refine ⟨mul_nonneg hl (sub_nonneg.mpr (cos_le_one _)),?_⟩
  unfold freq; nlinarith only [mul_le_mul_of_nonneg_left (neg_one_le_cos (momentum j)) hl]

theorem first_pos {l : ℝ} (hl : 0 < l) {j : ZMod N} (nj : j ≠ 0) : 0 < freq l j :=
  mul_pos hl (sub_pos.mpr (strict_cos nj))

theorem soft_mode (l : ℝ) : Tendsto (fun n : ℕ => l*(1-cos (2*π/(n:ℝ)))) atTop (𝓝 0) := by
  have q := (tendsto_const_nhds (x:=2*π)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa [Function.comp_def] using ((tendsto_const_nhds (x:=(1:ℝ))).sub ((Real.continuous_cos.tendsto _).comp q)).const_mul l

#print axioms chi_add
#print axioms orthogonal
#print axioms first_pos
#print axioms soft_mode
end SpinRing
end RTwo
