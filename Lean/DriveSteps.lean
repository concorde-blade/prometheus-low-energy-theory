module

public import SpinRecords

public section
namespace RTwo
namespace Drive
open NormedSpace Set
variable {A : Type*} [NormedRing A] {X Y Z W : A} {t r s : ℝ}

theorem telescope (x : ‖X‖ ≤ 1) (w : ‖W‖ ≤ 1) (e : ‖X-Z‖ ≤ r) (f : ‖Y-W‖ ≤ s) :
    ‖X*Y-Z*W‖ ≤ r+s := by
  rw [show X*Y-Z*W = (X-Z)*W + X*(Y-W) by noncomm_ring]
  exact (norm_add_le _ _).trans (add_le_add
    (((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) w)).trans e)
    (((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) x)).trans f))

variable [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [CStarRing A] [StarModule ℝ A]

omit [StarRing A] [CStarRing A] [StarModule ℝ A] in
theorem join_exp (B : A) (a c b : ℝ) :
    exp ((b-a) • B) = exp ((b-c) • B)*exp ((c-a) • B) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  rw [← exp_add_of_commute (((Commute.refl B).smul_left (b-c)).smul_right (c-a)),← add_smul]; ring_nf

variable [Nontrivial A]

/-- A skew generator removes the extensive part of the derivative. -/
theorem residual_step {f v : ℝ → A} (sk : star X = -X) (ht : 0 ≤ t)
    (d : ∀ s, HasDerivAt f (v s) s) (one : f 0 = 1) (h : ∀ s ∈ Ico 0 t, ‖v s - X*f s‖ ≤ r) :
    ‖f t - exp (t • X)‖ ≤ r*t := by
  have neg : star (-X) = -(-X) := by rw [star_neg,sk]
  have a (s : ℝ) : HasDerivAt (fun u => exp (u • (-X))*f u)
      (exp (s • (-X))*(v s-X*f s)) s := by
    have q := (hasDerivAt_exp_smul_const (-X) s).mul (d s)
    rw [show exp (s • (-X))*(v s-X*f s) = exp (s • (-X))*(-X)*f s + exp (s • (-X))*v s by noncomm_ring]
    exact q
  have p := segment a (C:=r) (fun s hs => (norm_mul_le _ _).trans
    (by rw [flow_norm neg,one_mul]; exact h s hs)) ht
  rw [zero_smul,exp_zero,one,one_mul] at p
  have j : exp (t • X)*exp (t • (-X)) = 1 := by
    have u := (unit_time sk t).2
    rwa [star_exp,star_smul,sk,star_trivial] at u
  have m := (norm_mul_le (exp (t • X)) (exp (t • (-X))*f t-1)).trans
    (by rw [flow_norm sk,one_mul]; exact p : _ ≤ r*t)
  rwa [mul_sub,← mul_assoc,j,one_mul,mul_one] at m

theorem exp_dist (sx : star X = -X) (sy : star Y = -Y) (ht : 0 ≤ t) (h : ‖X-Y‖ ≤ r) :
    ‖exp (t • X) - exp (t • Y)‖ ≤ r*t := by
  apply residual_step sy ht (f:=fun s => exp (s • X)) (v:=fun s => X*exp (s • X))
    (hasDerivAt_exp_smul_const' X) (by simp)
  intro s _; rw [← sub_mul]
  exact (norm_mul_le _ _).trans (by rw [flow_norm sx,mul_one]; exact h)

theorem jump_time (sx : star X = -X) (ht : 0 ≤ t) : ‖exp (t • X)-1‖ ≤ t*‖X‖ := by
  have a : star (t • X) = -(t • X) := by rw [star_smul,sx,star_trivial,smul_neg]
  exact (exp_jump a).trans_eq (by rw [norm_smul,Real.norm_of_nonneg ht])

set_option maxHeartbeats 500000 in
/-- The splitting constant is used only at fixed volume. It disappears
before taking the low-energy, volume-independent error bound. -/
theorem split_step (sx : star X = -X) (sy : star Y = -Y) (ht : 0 ≤ t) :
    ‖exp (t • X)*exp (t • Y)-exp (t • (X+Y))‖ ≤ (2*‖X‖*‖Y‖*t)*t := by
  have sxy : star (X+Y) = -(X+Y) := by rw [star_add,sx,sy,neg_add]
  apply residual_step sxy ht (f:=fun s => exp (s • X)*exp (s • Y))
    (v:=fun s => X*exp (s • X)*exp (s • Y)+exp (s • X)*(Y*exp (s • Y)))
    (fun s => (hasDerivAt_exp_smul_const' X s).mul (hasDerivAt_exp_smul_const' Y s)) (by simp)
  intro s h
  let E := exp (s • X); let F := exp (s • Y)
  change ‖X*E*F+E*(Y*F)-(X+Y)*(E*F)‖ ≤ _
  rw [show X*E*F+E*(Y*F)-(X+Y)*(E*F) = ((E-1)*Y-Y*(E-1))*F by noncomm_ring]
  apply (norm_mul_le _ _).trans; rw [flow_norm sy,mul_one]
  have w : ‖E-1‖ ≤ t*‖X‖ := (jump_time sx h.1).trans (mul_le_mul_of_nonneg_right h.2.le (norm_nonneg _))
  apply (norm_sub_le_of_le (norm_mul_le (E-1) Y) (norm_mul_le Y (E-1))).trans
  linarith only [mul_le_mul_of_nonneg_right w (norm_nonneg Y)]

#print axioms residual_step
#print axioms exp_dist
#print axioms split_step
end Drive
end RTwo
