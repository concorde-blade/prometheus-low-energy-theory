module

public import RampMultiplier

public section
namespace RTwo
namespace Ramp
open Symm
variable {K H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : K → Op H} {A : Op H} {b a : ℝ}

@[expose] noncomputable def scale (a b t : ℝ) := (a-t)/(a-b)
@[expose] noncomputable def cut (a b t : ℝ) := rise (scale a b t)

theorem below (h : b < a) {t : ℝ} (ht : t ≤ b) : cut a b t = 1 := by
  have bound : 1 ≤ scale a b t := (one_le_div (sub_pos.mpr h)).mpr (by linarith only [ht])
  rw [cut,rise,ite_eq_right (not_le.mpr (zero_lt_one.trans_le bound)),ite_eq_right (not_lt.mpr bound)]

theorem above (h : b < a) (t : ℝ) (ht : a ≤ t) : cut a b t = 0 := by
  have z : scale a b t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr h).le
  rw [cut,rise,ite_eq_left z]

theorem scaled_bracket (sp : Resolution P) (e : K → ℝ) (a b : ℝ) (X : Op H) :
    bracket (spectral P (scale a b ∘ e)) X = (-((a-b)⁻¹)) • bracket (spectral P e) X := by
  apply block_ext sp; intro i j
  rw [comm_entry sp,mul_smul_comm,smul_mul_assoc,comm_entry sp,smul_smul]
  congr 1; simp only [Function.comp_apply,scale]; ring

omit [CompleteSpace H] in
theorem comm_exchange {S A : Op H} (c : Commute A S) (X : Op H) :
    bracket A (bracket S X) = bracket S (bracket A X) := by
  calc
    _ = bracket S (bracket A X) + (A*S-S*A)*X-X*(A*S-S*A) := by unfold bracket; noncomm_ring
    _ = _ := by rw [c.eq]; simp

variable [FiniteDimensional ℂ H]

theorem single (adj : star A = A) (h : b < a) (X : Op H) :
    ‖bracket (calcReal A (cut a b)) X‖ ≤ (106/(a-b))*‖bracket A X‖ := by
  obtain ⟨u,e,rfl⟩ := finite_resolution A adj
  have sp := line_resolution u
  rw [real_of_resolution sp]
  apply (rise_cost sp (scale a b ∘ e) X).trans
  rw [scaled_bracket sp,norm_smul,Real.norm_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr (sub_pos.mpr h).le)),
    neg_neg,div_eq_mul_inv,mul_assoc]

theorem double (adj : star A = A) (h : b < a) (X : Op H) :
    let s := calcReal A (cut a b)
    ‖bracket s (bracket s X)‖ ≤ (106/(a-b))^2*‖bracket A (bracket A X)‖ := by
  have c : Commute A (calcReal A (cut a b)) := by
    obtain ⟨u,e,rfl⟩ := finite_resolution A adj
    rw [real_of_resolution (line_resolution u)]; exact diag_pair (line_resolution u) _ _
  apply (single adj h _).trans; rw [comm_exchange c,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (single adj h _) (div_nonneg (by norm_num) (sub_pos.mpr h).le)

theorem contraction (adj : star A = A) (a b : ℝ) : ‖calcReal A (cut a b)‖ ≤ 1 := by
  obtain ⟨u,e,rfl⟩ := finite_resolution A adj
  have sp := line_resolution u; rw [real_of_resolution sp]
  exact sp.contract _ (fun i => (rise_unit (scale a b (e i))).1) (fun i => (rise_unit (scale a b (e i))).2)

#print axioms single
#print axioms double
#print axioms contraction
end Ramp
end RTwo
