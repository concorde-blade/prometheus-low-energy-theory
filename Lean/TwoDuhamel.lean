module

public import HamiltonianLR
public import Mathlib.Analysis.Calculus.Deriv.Comp

public section
namespace RTwo
open NormedSpace ROne Set
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

@[expose] noncomputable def relay (B C x : A) (t s : ℝ) := evolve C (t-s) (evolve B s x)
@[expose] noncomputable def relaySource (B C x : A) (t s : ℝ) :=
  evolve C (t-s) (bracket (evolve B s x) (B-C))

theorem segment_signed {f v : ℝ → A} {t M : ℝ} (d : ∀ s, HasDerivAt f (v s) s)
    (bound : ∀ s, |s| ≤ |t| → |t-s| ≤ |t| → ‖v s‖ ≤ M) : ‖f t - f 0‖ ≤ |t| * M := by
  have a (s : ℝ) : HasDerivAt (fun u => f (u*t)) (t • v (s*t)) s := by
    simpa only [one_mul,Function.comp_def] using HasDerivAt.scomp s (d (s*t)) ((hasDerivAt_id' s).mul_const t)
  have bd (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) : ‖t • v (s*t)‖ ≤ |t| * M := by
    rw [norm_smul,Real.norm_eq_abs]; apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply bound
    · rw [abs_mul,abs_of_nonneg hs.1]; exact mul_le_of_le_one_left (abs_nonneg _) hs.2.le
    · rw [← one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2.le)]
      exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hs.1)
  simpa only [one_mul,zero_mul,mul_one] using segment a bd zero_le_one

variable [CompleteSpace A]

theorem evolve_difference (C x : A) (t s : ℝ) :
    evolve C (t-s) x = evolve C t (evolve (-C) s x) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have left : exp ((t-s) • (-C)) = exp (t • (-C)) * exp (s • C) := by
    rw [← exp_add_of_commute (((Commute.refl C).neg_left.smul_left t).smul_right s),
      sub_smul,smul_neg,smul_neg,sub_neg_eq_add]
  have right : exp ((t-s) • C) = exp (s • (-C)) * exp (t • C) := by
    rw [← exp_add_of_commute (((Commute.refl C).neg_left.smul_left s).smul_right t),
      sub_smul,smul_neg,add_comm,sub_eq_add_neg]
  simp only [evolve,left,right,neg_neg,mul_assoc]

theorem relay_deriv (B C x : A) (t s : ℝ) : HasDerivAt (relay B C x t) (relaySource B C x t s) s := by
  have d := moving_deriv (-C) (outgoing_deriv B x s)
  have e : bracket (evolve B s x) B + bracket (evolve B s x) (-C) = bracket (evolve B s x) (B-C) := by
    unfold bracket; noncomm_ring
  rw [e] at d
  have q := (d.const_mul (exp (t • (-C)))).mul_const (exp (t • C))
  have f (u : ℝ) : relay B C x t u = evolve C t (evolve (-C) u (evolve B u x)) :=
    evolve_difference _ _ _ _
  rw [funext f,relaySource,evolve_difference]; exact q

/-- A bounded source difference at every intermediate time suffices. This
version does not substitute different decompositions under the two signs. -/
theorem double_source {B C D E x : A} {t M : ℝ}
    (h : ∀ s, |s| ≤ |t| → |t-s| ≤ |t| → ‖relaySource B C x t s - relaySource D E x t s‖ ≤ M) :
    ‖(evolve B t x-evolve C t x) - (evolve D t x-evolve E t x)‖ ≤ |t| * M := by
  have d (s : ℝ) := (relay_deriv B C x t s).sub (relay_deriv D E x t s)
  have p := segment_signed d h
  rw [show evolve B t x - evolve C t x - (evolve D t x - evolve E t x) =
    (evolve B t x - evolve D t x) - (evolve C t x - evolve E t x) by abel]
  simpa only [Pi.sub_apply,relay,sub_self,sub_zero,show ∀ x y : A, evolve x 0 y = y by simp [evolve]] using p

variable [StarRing A] [CStarRing A] [Nontrivial A] [StarModule ℝ A]

theorem single_source {B C x : A} {t M : ℝ} (sc : star C = -C)
    (h : ∀ s, |s| ≤ |t| → ‖bracket (evolve B s x) (B-C)‖ ≤ M) :
    ‖evolve B t x - evolve C t x‖ ≤ |t| * M := by
  have p := segment_signed (t:=t) (M:=M) (relay_deriv B C x t)
    (fun s hs _ => (evolve_norm sc _ _).trans (h s hs))
  simpa only [relay,sub_self,sub_zero,show ∀ x y : A, evolve x 0 y = y by simp [evolve]] using p

#print axioms segment_signed
#print axioms relay_deriv
#print axioms double_source
#print axioms single_source
end RTwo
