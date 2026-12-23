module

public import PieceFlow

public section
namespace RTwo
namespace Chrono
open Set Drive
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] [CStarRing A]
  [StarModule ℝ A] {U X : ℝ → A} {u G d : A} {a b s : ℝ}

@[expose] def act (u x : A) := u*x*star u
@[expose] def pull (U : ℝ → A) (b s : ℝ) (x : A) := act (U b) (star (U s)*x*U s)

theorem act_deriv (dU : HasDerivAt U (G * U s) s) (sk : star G = -G) (x : A) :
    HasDerivAt (fun t => act (U t) x) (bracket G (act (U s) x)) s := by
  have h := (dU.mul_const x).mul (star_derivative dU)
  rw [star_mul,sk] at h
  convert h using 1 <;> try rfl
  unfold bracket act; noncomm_ring

theorem pull_deriv (dU : HasDerivAt U (G * U s) s) (sk : star G = -G) (b : ℝ)
    (dx : HasDerivAt X d s) :
    HasDerivAt (fun t => pull U b t (X t)) (pull U b s (d - bracket G (X s))) s := by
  have h := ((((star_derivative dU).mul dx).mul dU).const_mul (U b)).mul_const (star (U b))
  rw [star_mul,sk] at h
  convert h using 1 <;> try rfl
  simp only [pull,act,bracket,Pi.mul_apply]; noncomm_ring

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem pull_cont (cu : ContinuousOn U (Icc a b)) (cx : ContinuousOn X (Icc a b)) :
    ContinuousOn (fun t => pull U b t (X t)) (Icc a b) :=
  (continuousOn_const.mul ((cu.star.mul cx).mul cu)).mul continuousOn_const

omit [NormedAlgebra ℝ A] [StarModule ℝ A] [CStarRing A] in
theorem pull_left (init : U a = 1) (b : ℝ) (x : A) : pull U b a x = act (U b) x := by
  simp only [pull,init,star_one,one_mul,mul_one]

omit [NormedAlgebra ℝ A] [StarModule ℝ A] [CStarRing A] in
theorem pull_right (un : U b ∈ unitary A) (x : A) : pull U b b x = x := by
  unfold pull act
  rw [← mul_assoc,← mul_assoc,un.2,one_mul,mul_assoc,un.2,mul_one]

variable [Nontrivial A]

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem act_bound (un : u ∈ unitary A) (x : A) : ‖act u x‖ ≤ ‖x‖ := by
  have h := CStarRing.norm_of_mem_unitary un
  exact (norm_mul_le _ _).trans (by rw [norm_star,h,mul_one]; exact (norm_mul_le _ _).trans_eq (by rw [h,one_mul]))

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem pull_bound (ub : U b ∈ unitary A) (us : U s ∈ unitary A) (x : A) : ‖pull U b s x‖ ≤ ‖x‖ := by
  apply (act_bound ub _).trans
  have h := CStarRing.norm_of_mem_unitary us
  exact (norm_mul_le _ _).trans (by rw [h,mul_one]; exact (norm_mul_le _ _).trans_eq (by rw [norm_star,h,one_mul]))

#print axioms act_deriv
#print axioms pull_deriv
#print axioms pull_bound
end Chrono
end RTwo
