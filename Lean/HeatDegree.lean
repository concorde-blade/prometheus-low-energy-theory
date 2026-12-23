module

public import HeatChain

public section
namespace RTwo
namespace Thermal
open ROne
variable {C rate V β g top : ℝ} {a d : ℕ} {z : Schedule C a rate}

/-- The exact degree in S46, with the already fixed radius ratio 16384. -/
@[expose] noncomputable def degree (d : ℕ) := ⌈(d:ℝ)*Real.log 16384 / Real.log (3/2)⌉₊

theorem degree_bound (d : ℕ) : (16384:ℝ)^d ≤ (3/2)^degree d := by
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 3/2))).mp (Nat.le_ceil _)

theorem initial_power (z : Schedule C a rate) (n : ℕ) : (3/2:ℝ)^n ≤ z.u n := by
  exact le_mul_of_one_le_left (by positivity) z.hb

theorem stopping_index (z : Schedule C a rate) (hb : 0 ≤ β) (ht : 0 ≤ top) :
    ∃ n : ℕ, 4*β*top ≤ z.u n ∧ (3/2:ℝ)^n ≤ (1+6*top)*(1+β) := by
  have exists_step : ∃ n, 4*β*top ≤ z.u n := by
    obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (4*β*top) (by norm_num : (1:ℝ) < 3/2)
    exact ⟨n,h.le.trans (initial_power z n)⟩
  refine ⟨Nat.find exists_step,Nat.find_spec exists_step,?_⟩
  cases e : Nat.find exists_step with
  | zero => rw [pow_zero]; nlinarith only [hb,ht,mul_nonneg ht hb]
  | succ n =>
    have before : z.u n < 4*β*top := lt_of_not_ge (Nat.find_min exists_step
      (show n < Nat.find exists_step by rw [e]; exact Nat.lt_succ_self _))
    exact (initial_power z (n+1)).trans (by rw [z.u_succ]; nlinarith only [before,hb,ht])

@[expose] noncomputable def radiusCost (z : Schedule C a rate) (d : ℕ) (top : ℝ) :=
  (z.R+1)^d*(1+6*top)^degree d

theorem radiusCost_pos (z : Schedule C a rate) (d : ℕ) (ht : 0 ≤ top) : 0 ≤ radiusCost z d top := by
  unfold radiusCost; have := z.hr; positivity

theorem radius_bill (z : Schedule C a rate) (d : ℕ) (n : ℕ) (h : (3/2:ℝ)^n ≤ (1+6*top)*(1+β)) :
    ((⌊z.radius n⌋₊:ℝ)+1)^d ≤ radiusCost z d top*(1+β)^degree d := by
  have m : (⌊z.radius n⌋₊:ℝ)+1 ≤ (z.R+1)*16384^n := by
    have g := Nat.floor_le (z.radius_pos n).le
    rw [Schedule.radius] at g
    change (⌊z.R*16384^n⌋₊:ℝ)+1 ≤ _
    rw [add_mul,one_mul]; exact add_le_add g (one_le_pow₀ (by norm_num))
  apply (pow_le_pow_left₀ (by positivity) m d).trans
  rw [mul_pow,← pow_mul,mul_comm n d,pow_mul,radiusCost,mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by have := z.hr; positivity)
  apply (pow_le_pow_left₀ (by positivity) (degree_bound d) n).trans
  rw [← pow_mul,mul_comm (degree d),pow_mul]; exact pow_le_pow_left₀ (by positivity) h _

theorem stop_pos : 0 < stopFactor := by
  have h := Real.exp_lt_one_iff.mpr (by norm_num : -(1/4:ℝ) < 0)
  have e := sub_pos.mpr h; unfold stopFactor; positivity

theorem entry_nonneg (z : Schedule C a rate) (g top : ℝ) : 0 ≤ entryFee z g top :=
  mul_nonneg (Real.sqrt_nonneg _) (ratio_pos _ _)

#print axioms degree_bound
#print axioms stopping_index
#print axioms radius_bill
end Thermal
end RTwo
