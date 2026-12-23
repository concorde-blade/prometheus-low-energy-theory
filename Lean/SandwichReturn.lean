module

public import LocalBridge

public section
namespace RTwo
namespace Response
open Symm Reduction
variable {A : Type*} [NormedRing A] {V W x y e E : A}

theorem bookends (eq : E = W * e * V) (l : e*(V*W) = e) (r : V*W*e = e) :
    E * (x-W*y*V) * E = -(W * (e * (y-V*x*W) * e) * V) := by
  have a : E*W = W*e := by rw [eq,mul_assoc,mul_assoc,l]
  have b : V*E = e*V := by rw [eq,← mul_assoc,← mul_assoc,r]
  rw [mul_sub,sub_mul,← mul_assoc E (W*y),← mul_assoc E W,a,mul_assoc _ V E,b,eq]
  noncomm_ring

theorem shrink_pair (v : ‖V‖ ≤ 1) (w : ‖W‖ ≤ 1) (x : A) : ‖W*x*V‖ ≤ ‖x‖ := by
  simpa only [one_mul,mul_one] using bound_prod (bound_prod w (le_refl ‖x‖)) v

theorem return_bound (eq : E = W * e * V) (l : e*(V*W) = e) (r : V*W*e = e)
    (v : ‖V‖ ≤ 1) (w : ‖W‖ ≤ 1) (x y : A) :
    ‖E*(x-W*y*V)*E‖ ≤ ‖e*(y-V*x*W)*e‖ := by
  rw [bookends eq l r,norm_neg]; exact shrink_pair v w _

theorem trivial_bound (v : ‖V‖ ≤ 1) (w : ‖W‖ ≤ 1) (q : ‖E‖ ≤ 1) (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) :
    ‖E*(x-W*y*V)*E‖ ≤ 2 := by
  exact (shrink_pair q q _).trans ((bound_sub a ((shrink_pair v w _).trans b)).trans_eq (by norm_num))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {K P U : Op H} {a b : ℝ}

theorem low_endpoints (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (u : U ∈ unitary (Op H)) (kill : (1-P)*U*calcReal K (inWindow a) = 0) (h : b < a) :
    let e := calcReal (reduced K P U a) (closedWindow b)
    let E := calcReal K (closedWindow b)
    E = star U*P*e*(P*U) ∧ e*P = e ∧ P*e = e := by
  have eq := (compression_rotated hk u.1 u.2 hp idp kill).2.2 b h
  obtain ⟨l,r⟩ := support (rotated_self hk U) hp idp (closedWindow b) (a:=a) (ite_eq_right (not_le.mpr h))
  dsimp only; refine ⟨?_,r,l⟩
  unfold reduced; rw [mul_assoc (star U) P,l,← mul_assoc,mul_assoc (star U) _ P,r,← eq,rotate_back u.1]

#print axioms bookends
#print axioms low_endpoints
end Response
end RTwo
