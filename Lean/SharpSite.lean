module

public import UniformGraph

public section
namespace RTwo
namespace Sharp
open Symm Response Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Q U : Op H} {g l a μ : ℝ}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

omit [CompleteSpace H] in
theorem range_vector (idq : Q*Q = Q) (nz : Q ≠ 0) : ∃ x, x ≠ 0 ∧ Q x = x := by
  obtain ⟨y,hy⟩ : ∃ y, Q y ≠ 0 := by by_contra! h; apply nz; ext x; exact h x
  exact ⟨Q y,hy,congrArg (fun T : Op H => T y) idq⟩

omit [CompleteSpace H] in
theorem site_eq (Q : Op H) (g l : ℝ) : g • Q + l • (-Q) = (g-l) • Q := by
  rw [smul_neg,sub_smul,sub_eq_add_neg]

theorem price_form (hq : star Q = Q) (idq : Q*Q = Q) (g : ℝ) (x : H) :
    form (g • Q) x = g*‖Q x‖^2 := by
  rw [← projection_form hq idq]; change inner ℝ x (g • Q x) = g*inner ℝ x (Q x)
  rw [real_inner_smul_right]

theorem ground_site (hq : star Q = Q) (idq : Q*Q = Q) (proper : Q ≠ 1) (lt : l < g) :
    Ground (g • Q + l • (-Q)) 0 := by
  have p : (1-Q)*(1-Q) = 1-Q := by rw [sub_mul,one_mul,mul_sub,mul_one,idq,sub_self,sub_zero]
  obtain ⟨x,nx,hx⟩ := range_vector p (sub_ne_zero.mpr (Ne.symm proper))
  have e : Q x = 0 := by change x-Q x = x at hx; exact sub_eq_self.mp hx
  rw [site_eq]; refine ⟨⟨x,nx,?_⟩,?_⟩
  · change (g-l) • Q x = _; rw [e,smul_zero,zero_smul]
  · intro v; rw [zero_mul,price_form hq idq]; exact mul_nonneg (sub_nonneg.mpr lt.le) (sq_nonneg _)

/-- Test on U* applied to a nonzero excited vector, rather than on an
excited vector of the bare Hamiltonian. Thus even arbitrary nonlocal U
cannot improve the coefficient. -/
theorem price_obstruction (hq : star Q = Q) (idq : Q*Q = Q) (nz : Q ≠ 0) (lt : l < g)
    (un : U ∈ unitary (Op H)) (h : ∀ x, μ*form (star U*(g • Q)*U) x ≤ form ((g-l) • Q) x) : μ*g ≤ g-l := by
  obtain ⟨x,nx,hx⟩ := range_vector idq nz
  have p := h (star U x)
  rw [dress_form,Sector.forth un,price_form hq idq,hx,price_form hq idq,← mul_assoc] at p
  have b : ‖Q (star U x)‖ ≤ ‖x‖ := by
    apply (Q.le_of_opNorm_le (proj_contract hq idq) _).trans
    rw [one_mul,unitary_norm (V:=star U) (by rw [star_star]; exact un.2)]
  exact le_of_mul_le_mul_right (p.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) b 2)
    (sub_nonneg.mpr lt.le))) (pow_pos (norm_pos_iff.mpr nx) _)

variable [FiniteDimensional ℂ H]

theorem open_obstruction (hq : star Q = Q) (idq : Q*Q = Q) (nz : Q ≠ 0) (lt : l < g)
    (un : U ∈ unitary (Op H)) (h : (1-(1-Q))*U*calcReal ((g-l) • Q) (inWindow a) = 0) : a ≤ g-l := by
  by_contra! ha
  have pos := sub_pos.mpr lt
  have adj : star ((g-l) • Q) = (g-l) • Q := by rw [star_smul,star_trivial,hq]
  have e : ((g-l) • Q)*Q = (g-l) • Q := by rw [smul_mul_assoc,idq]
  have z : ((g-l) • Q)*(1-Q) = (0:ℝ) • (1-Q) := by rw [mul_sub,mul_one,e,sub_self,zero_smul]
  have both : calcReal ((g-l) • Q) (inWindow a) = 1 := by
    calc
      _ = inWindow a 0 • (1-Q) + inWindow a (g-l) • Q := by
        rw [← calc_eigen adj (inWindow a) z,← calc_eigen adj (inWindow a) e,← mul_add,sub_add_cancel,mul_one]
      _ = 1 := by simp [inWindow,ha,pos.trans ha]
  rw [both,mul_one,sub_sub_cancel] at h
  apply nz; rw [← mul_one Q,← un.2,← mul_assoc,h,zero_mul]

#print axioms ground_site
#print axioms price_obstruction
#print axioms open_obstruction
end Sharp
end RTwo
