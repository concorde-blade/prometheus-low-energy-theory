module

public import ModelComparison

public section
namespace RTwo
open NormedSpace ROne Set
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {v t m K : ℝ} {C : A}

theorem barrier_deriv (m v t : ℝ) : HasDerivAt (fun s : ℝ => m * Real.exp (v*s))
    (m*v*Real.exp (v*t)) t := by
  have a := (hasDerivAt_exp_smul_const v t).const_mul m
  simpa only [← Real.exp_eq_exp_ℝ,smul_eq_mul,mul_assoc,mul_comm,mul_left_comm] using a

omit [CompleteSpace A] in
/-- A scalar supersolution gives a bound even if the trajectory norm is not
itself differentiable. The rate v is chosen from interaction prices only. -/
theorem barrier_compare {f df : ℝ → A} (hv : 0 < v) (ht : 0 ≤ t)
    (d : ∀ s, HasDerivAt f (df s) s) (hm : 0 ≤ m) (hk : 0 ≤ K) (start : ‖f 0‖ ≤ m)
    (growth : ∀ s ∈ Ico 0 t, ‖df s‖ ≤ K*Real.exp (v*s)) :
    ‖f t‖ ≤ (m+K/v)*Real.exp (v*t) := by
  have c : Continuous f := continuous_iff_continuousAt.mpr (fun s => (d s).continuousAt)
  have init : ‖f 0‖ ≤ (m+K/v)*Real.exp (v*0) := by
    rw [mul_zero,Real.exp_zero,mul_one]; exact start.trans (le_add_of_nonneg_right (by positivity))
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a:=0) (b:=t) c.continuousOn
    (fun s _ => (d s).hasDerivWithinAt) init (barrier_deriv (m+K/v) v) ?_ (right_mem_Icc.mpr ht)
  intro s hs; apply (growth s hs).trans; apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [add_mul,div_mul_cancel₀ _ hv.ne']; exact le_add_of_nonneg_left (by positivity)

theorem damped_max (f : ℝ → ℝ) (hc : Continuous f) (hn : ∀ s, 0 ≤ f s)
    (v : ℝ) (ht : 0 ≤ t) : ∃ b : ℝ, 0 ≤ b ∧ (∀ s ∈ Icc 0 t, f s ≤ b*Real.exp (v*s)) ∧
    ∃ s ∈ Icc 0 t, f s = b*Real.exp (v*s) := by
  have cont : Continuous (fun s => f s / Real.exp (v*s)) :=
    hc.div (Real.continuous_exp.comp (continuous_const.mul continuous_id')) (fun _ => (Real.exp_pos _).ne')
  obtain ⟨x,hx,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) cont.continuousOn
  exact ⟨f x / Real.exp (v*x),div_nonneg (hn _) (Real.exp_pos _).le,
    fun s hs => (div_le_iff₀ (Real.exp_pos _)).mp (h hs),x,hx,(div_mul_cancel₀ _ (Real.exp_pos _).ne').symm⟩

variable [StarRing A] [CStarRing A] [Nontrivial A] [StarModule ℝ A]

theorem moving_barrier {f df : ℝ → A} (sk : star C = -C) (hv : 0 < v) (ht : 0 ≤ t)
    (d : ∀ s, HasDerivAt f (df s) s) (hm : 0 ≤ m) (hk : 0 ≤ K) (start : ‖f 0‖ ≤ m)
    (growth : ∀ s ∈ Ico 0 t, ‖df s - bracket (f s) C‖ ≤ K * Real.exp (v*s)) :
    ‖f t‖ ≤ (m+K/v)*Real.exp (v*t) := by
  have sk' : star (-C) = -(-C) := by rw [star_neg,sk]
  have d' (s : ℝ) : HasDerivAt (fun u => evolve (-C) u (f u))
      (evolve (-C) s (df s - bracket (f s) C)) s := by
    have a := moving_deriv (-C) (d s)
    rw [show df s + bracket (f s) (-C) = df s - bracket (f s) C by unfold bracket; noncomm_ring] at a
    exact a
  have h := barrier_compare hv ht d' hm hk ((evolve_norm sk' 0 _).trans start)
    (fun s hs => (evolve_norm sk' s _).trans (growth s hs))
  have p := (evolve_norm sk t _).trans h
  rwa [undo] at p

#print axioms barrier_compare
#print axioms damped_max
#print axioms moving_barrier
end RTwo
