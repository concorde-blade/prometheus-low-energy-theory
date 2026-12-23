module

public import HermitianLift

public section
namespace RTwo
namespace Relay
open ROne
variable {A J : Type*} [NormedRing A] [StarRing A] {U P Q h : A}

@[expose] def moveBy (U x : A) := rotate U x - x

theorem rotate_product (u : star U*U = 1) (x y : A) :
    rotate U x * rotate U y = rotate U (x*y) := by
  rw [rotate,rotate,rotate,← mul_assoc,← mul_assoc,mul_assoc _ (star U) U,u,mul_one,mul_assoc U]

/-- Only in the bare corner is the cost of rotating a one-site term
quadratic. This avoids a global comparison of the two unitaries and
avoids a first-order expansion with a volume-dependent remainder. -/
theorem paired_drift (u : star U*U = 1) (left : P*Q = 0) (right : h*P = 0) (hit : Q*h = h) :
    P*(moveBy U Q * moveBy U h)*P = P*rotate U h*P := by
  rw [← mul_assoc P,moveBy,moveBy,mul_sub P,left,sub_zero,mul_assoc _ _ P,sub_mul,right,sub_zero,
    ← mul_assoc _ (rotate U h) P, mul_assoc P (rotate U Q),rotate_product u,hit]

variable [Fintype J] [NormedAlgebra ℝ A] {q H Y : J → A} {t : ℝ} {T : A}

@[expose] def whole (U h Y : A) (t : ℝ) := moveBy U h + t • rotate U Y
@[expose] def paired (U Q h Y : A) (t : ℝ) := moveBy U Q * moveBy U h + t • moveBy U Y

theorem sum_whole (eq : (∑ i, Y i) = T) (U : A) (H : J → A) (t : ℝ) :
    (∑ i, whole U (H i) (Y i) t) = rotate U ((∑ i, H i) + t • T) - ∑ i, H i := by
  simp only [whole,moveBy,rotate,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.smul_sum,
    ← Finset.sum_mul,← Finset.mul_sum,eq,mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
  abel

theorem sum_paired (u : star U*U = 1) (left : ∀ i, P*q i = 0) (right : ∀ i, H i*P = 0)
    (hit : ∀ i, q i*H i = H i) (eq : (∑ i, Y i) = T) (t : ℝ) :
    P*(∑ i, paired U (q i) (H i) (Y i) t)*P = P*(rotate U ((∑ i, H i) + t • T) - t • T)*P := by
  simp only [paired,Finset.sum_add_distrib,mul_add,add_mul]
  rw [Finset.mul_sum,Finset.sum_mul]
  simp_rw [fun i => paired_drift u (left i) (right i) (hit i)]
  simp only [moveBy,rotate,Finset.sum_sub_distrib,← Finset.smul_sum,← Finset.sum_mul,← Finset.mul_sum,
    eq,mul_add,add_mul,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,smul_sub]
  abel

variable [StarModule ℝ A]

omit [Fintype J] in
theorem rotated_remainders (U P : A) (hp : star P = P) (hh : star h = h) (ht : star T = T) (t : ℝ) :
    star (rotate U (h+t • T)-h) = rotate U (h+t • T)-h ∧
    star (P*(rotate U (h+t • T) - t • T)*P) = P*(rotate U (h+t • T) - t • T)*P := by
  simp only [rotate,star_sub,star_mul,star_star,star_add,star_smul,star_trivial,hp,hh,ht,mul_assoc,and_self]

#print axioms paired_drift
#print axioms sum_paired
end Relay
end RTwo
