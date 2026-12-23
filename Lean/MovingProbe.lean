module

public import DampedFlow

public section
namespace RTwo
open ROne Set NormedSpace
variable {A : Type*} [NormedRing A] {x y R B C : A}

theorem probe_residual (h : Commute (C-R) y) (x B : A) :
    bracket (bracket x B) y + bracket x (bracket y R) - bracket (bracket x y) C =
    bracket (bracket x (B-C)) y := by
  have eq : bracket y R = bracket y C := by
    have t := h.eq; rw [sub_mul,mul_sub] at t; unfold bracket
    calc
      _ = y*C - (y*C-y*R) - R*y := by abel
      _ = _ := by rw [← t]; abel
  rw [eq]; unfold bracket; noncomm_ring

variable [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
theorem commute_evolution (h : Commute x B) (a : Commute x y) (s : ℝ) :
    Commute x (evolve B s y) :=
  (((h.neg_right.smul_right s).exp_right).mul_right a).mul_right (h.smul_right s).exp_right

theorem two_path_derivative (B R x y : A) (s : ℝ) :
    HasDerivAt (fun u => bracket (evolve B u x) (evolve R u y))
      (bracket (bracket (evolve B s x) B) (evolve R s y) +
        bracket (evolve B s x) (bracket (evolve R s y) R)) s := by
  have a := outgoing_deriv B x s; have b := outgoing_deriv R y s
  have h := (a.mul b).sub (b.mul a)
  convert h using 1 <;> try rfl
  simp only [bracket]; abel

variable [StarRing A] [CStarRing A] [Nontrivial A] [StarModule ℝ A] {v t m k : ℝ}

/-- Use the on-site part R of the test region to transport the test backwards.
On-site frequencies are unrestricted: only the removed interaction B-C is paid. -/
theorem moving_probe (sk : star C = -C) (sr : star R = -R) (far : Commute (C-R) y)
    (apart : Commute (C-R) R) (hv : 0 < v) (ht : 0 ≤ t) (hm : 0 ≤ m) (hk : 0 ≤ k)
    (start : ‖bracket x (evolve (-R) t y)‖ ≤ m)
    (cost : ∀ s ∈ Ico 0 t, ‖bracket (evolve B s x) (B-C)‖ ≤ k * Real.exp (v*s)) :
    ‖bracket (evolve B t x) y‖ ≤ (m+2*‖y‖*k/v)*Real.exp (v*t) := by
  let w := evolve (-R) t y
  have sr' : star (-R) = -(-R) := by rw [star_neg,sr]
  have h (s : ℝ) : Commute (C-R) (evolve R s w) :=
    commute_evolution apart (commute_evolution apart.neg_right far t) s
  have init : ‖bracket (evolve B 0 x) (evolve R 0 w)‖ ≤ m := by simpa [evolve,w] using start
  have a := moving_barrier sk hv ht (two_path_derivative B R x w) hm (show 0 ≤ 2*‖y‖*k by positivity) init
  rw [show evolve R t w = y from undo R t y] at a
  apply a; intro s hs; rw [probe_residual (h s)]
  have price : ‖evolve R s w‖ ≤ ‖y‖ := (evolve_norm sr _ _).trans (evolve_norm sr' _ _)
  apply (bracket_cost _ _).trans
  rw [mul_assoc (2*‖y‖)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left price (by norm_num)) (cost s hs) (norm_nonneg _) (by positivity)

#print axioms two_path_derivative
#print axioms moving_probe
end RTwo
