module

public import GroundEnergy
public import SpectralWindow

public section
namespace RTwo
open ROne
variable {K H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {P : K → (H →L[ℂ] H)} {e : K → ℝ} {a t : ℝ}
  {R U : H →L[ℂ] H}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

@[expose] noncomputable def cutBelow (P : K → (H →L[ℂ] H)) (e : K → ℝ) (a : ℝ) :=
  spectral P (fun k => if e k < a then 1 else 0)

@[expose] noncomputable def realOp (B : H →L[ℂ] H) := B.toLinearMap.restrictScalars ℝ

variable (sp : Resolution P)
include sp in
theorem outside_cut {x : H} (h : cutBelow P e a x = 0) : a * ‖x‖^2 ≤ form (spectral P e) x := by
  rw [spectral_form sp,← proj_squares sp x,Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  rcases le_or_gt a (e i) with he|he
  · exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
  · have eq : P i * cutBelow P e a = P i := by rw [cutBelow,spectral_row sp,ite_eq_left he,one_smul]
    have z : P i x = 0 := by
      have eq' : P i (cutBelow P e a x) = P i x := congrArg (fun L : H →L[ℂ] H => L x) eq
      rw [← eq',h,map_zero]
    simp [z]

include sp in
theorem window_data (hr : star R = R) (incl : R * cutBelow P e a = cutBelow P e a) :
    LowWindow.Data (realOp (spectral P e)) (realOp R) (realOp (cutBelow P e a)) a := by
  constructor
  · have eq : cutBelow P e a * cutBelow P e a = cutBelow P e a := by
      rw [cutBelow,sp.multiply]; congr 1; funext k; split <;> simp
    intro x; exact congrArg (fun L : H →L[ℂ] H => L x) eq
  · intro x y; change inner ℝ (R x) y = inner ℝ x (R y)
    conv_lhs => rw [← hr,dual_vec]
  · intro x y; exact (spectral_sym sp _ x y).symm
  · have eq : cutBelow P e a * spectral P e = spectral P e * cutBelow P e a := by
      rw [cutBelow,sp.multiply,sp.multiply]; congr 1; funext k; exact mul_comm _ _
    intro x; exact congrArg (fun L : H →L[ℂ] H => L x) eq
  · intro x; exact congrArg (fun L : H →L[ℂ] H => L x) incl
  · intro x h; exact outside_cut sp (x:=x) h

include sp in
theorem no_pollution (hr : star R = R) (incl : R * cutBelow P e a = cutBelow P e a) (lt : t < a) (x : H) :
    spectral P e x = t • x ↔ R x = x ∧ R (spectral P e x) = t • x :=
  LowWindow.exact_vectors (window_data sp hr incl) lt x

@[expose] noncomputable def pull (U R : H →L[ℂ] H) := star U * R * U

omit [Fintype K] in
theorem pull_self (U : H →L[ℂ] H) (hr : star R = R) : star (pull U R) = pull U R := by
  rw [pull,star_mul,star_mul,star_star,hr,← mul_assoc]

omit [Fintype K] in
theorem pull_mul (hu : U * star U = 1) (X Y : H →L[ℂ] H) : pull U X * pull U Y = pull U (X*Y) := by
  rw [pull,pull,pull,mul_assoc (star U * X),← mul_assoc U,← mul_assoc U,hu,one_mul]; simp only [mul_assoc]

omit [Fintype K] in
theorem pull_incl (hu : star U * U = 1) {L : H →L[ℂ] H} (kill : (1-R)*U*L = 0) :
    pull U R * L = L := by
  rw [one_sub_mul,sub_mul,sub_eq_zero] at kill
  rw [pull,mul_assoc (star U) R,mul_assoc,← kill,← mul_assoc,hu,one_mul]

include sp in
theorem pull_resolution (hu : star U * U = 1) (hu' : U * star U = 1) :
    Resolution (fun k => pull U (P k)) := by
  constructor
  · simp only [pull,← Finset.sum_mul,← Finset.mul_sum,sp.full,mul_one,hu]
  · exact fun k => pull_self U (sp.adj k)
  · intro k; rw [pull_mul hu',sp.proj]
  · intro i j h; rw [pull_mul hu',sp.orth i j h,pull,mul_zero,zero_mul]

theorem pull_spectral (U : H →L[ℂ] H) (P : K → (H →L[ℂ] H)) (e : K → ℝ) :
    spectral (fun k => pull U (P k)) e = star U * spectral P e * U := by
  change (∑ k, e k • (star U * P k * U)) = star U * (∑ k, e k • P k) * U
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]

#print axioms outside_cut
#print axioms no_pollution
#print axioms pull_resolution
end RTwo
