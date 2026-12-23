module

public import LocalInverse

public section
namespace RTwo
open ROne
variable {A : Type*} [NormedRing A] [StarRing A]

@[expose] def sw (R q A₀ : A) : A := R*A₀*q - star (R*A₀*q)
@[expose] def rectangular (q A₀ : A) := (1-q)*A₀*q
@[expose] def eraseRect (q A₀ : A) := A₀ - (rectangular q A₀ + star (rectangular q A₀))

theorem sw_skew (R q v : A) : star (sw R q v) = -sw R q v := by
  rw [sw,star_sub,star_star,neg_sub]

theorem sw_cancel {h R q : A} (hh : star h = h) (hq : star q = q) (inv : h*R = 1-q)
    (zero : h*q = 0) (v : A) : v + bracket (sw R q v) h = eraseRect q v := by
  have z : q*h = 0 := by simpa only [star_mul,hh,hq,star_zero] using congrArg star zero
  let x := R*v*q
  have r : x*h = 0 := by unfold x; rw [mul_assoc,z,mul_zero]
  have l : h*x = rectangular q v := by unfold x; rw [← mul_assoc,← mul_assoc,inv]; rfl
  have rs := congrArg star r; rw [star_mul,hh,star_zero] at rs
  have ls := congrArg star l; rw [star_mul,hh] at ls
  change v + ((x-star x)*h-h*(x-star x)) = _
  rw [sub_mul,mul_sub,r,l,ls,rs,eraseRect]; abel

theorem sw_gauge {R q : A} (hr : star R = R) (hq : star q = q) (zero : R*q = 0) (v : A) :
    q * sw R q v * q = 0 := by
  have z := congrArg star zero; rw [star_mul,hr,hq,star_zero] at z
  have l : q * (R*v*q) = 0 := by rw [← mul_assoc,← mul_assoc,z,zero_mul,zero_mul]
  have r := congrArg star l; rw [star_mul,hq,star_zero] at r
  rw [sw,mul_sub,l,sub_mul,zero_mul,mul_assoc,r,mul_zero,sub_zero]

theorem eraseRect_self {v : A} (hv : star v = v) (q : A) : star (eraseRect q v) = eraseRect q v := by
  rw [eraseRect,star_sub,hv,star_add,star_star,add_comm]

theorem eraseRect_right {v q : A} (hq : star q = q) (idq : q*q = q) :
    eraseRect q v * q = q * v * q := by
  have l : rectangular q v * q = rectangular q v := by rw [rectangular,mul_assoc,idq]
  have r : star (rectangular q v)*q = 0 := by
    rw [rectangular,star_mul,star_mul,star_sub,star_one,hq,mul_assoc,mul_assoc,
      one_sub_mul,idq,sub_self,mul_zero,mul_zero]
  rw [eraseRect,sub_mul,add_mul,l,r,add_zero,rectangular,one_sub_mul,sub_mul]; abel

theorem eraseRect_block {v q : A} (hv : star v = v) (hq : star q = q) (idq : q*q = q) :
    Commute (eraseRect q v) q := by
  have a := eraseRect_right (v:=v) hq idq
  have b := congrArg star a
  rw [star_mul,eraseRect_self hv,hq,star_mul,star_mul,hv,hq,← mul_assoc] at b
  exact a.trans b.symm

theorem sw_cost [NormedStarGroup A] {R q : A} {g : ℝ} (hr : ‖R‖ ≤ 1/g) (hq : ‖q‖ ≤ 1) (v : A) :
    ‖sw R q v‖ ≤ 2/g*‖v‖ := by
  have h : ‖R*v*q‖ ≤ 1/g * ‖v‖ := calc
    _ ≤ ‖R*v‖ * ‖q‖ := norm_mul_le _ _
    _ ≤ ‖R*v‖ := mul_le_of_le_one_right (norm_nonneg _) hq
    _ ≤ 1/g * ‖v‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  apply (norm_sub_le _ _).trans; rw [norm_star]; exact (add_le_add h h).trans_eq (by ring)

theorem eraseRect_cost [NormedStarGroup A] [NormOneClass A] {q : A} (hq : ‖q‖ ≤ 1) (v : A) :
    ‖eraseRect q v‖ ≤ 5*‖v‖ := by
  have a : ‖1-q‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have b : ‖rectangular q v‖ ≤ 2*‖v‖ := ((norm_mul_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hq)).trans
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right a (norm_nonneg _)))
  apply (norm_sub_le _ _).trans
  apply (add_le_add le_rfl (norm_add_le _ _)).trans
  rw [norm_star]; linarith only [b]

#print axioms sw_cancel
#print axioms sw_gauge
#print axioms eraseRect_block
#print axioms sw_cost
end RTwo
