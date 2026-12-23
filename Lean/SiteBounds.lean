module

public import SpinEnergy

public section
namespace RTwo
open ROne
variable {K H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {P : K → (H →L[ℂ] H)} {Q A : H →L[ℂ] H} {E : K → ℝ} {g top : ℝ}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

theorem projection_form (adj : star Q = Q) (idem : Q*Q = Q) (x : H) : form Q x = ‖Q x‖^2 := by
  have h := dress_form 1 Q x
  rw [mul_one,adj,idem] at h
  exact h.trans (real_inner_self_eq_norm_sq _)

theorem eigen_witness (sp : Resolution P) (eq : spectral P E = A) {i : K} (nz : P i ≠ 0) :
    ∃ x : H, x ≠ 0 ∧ A x = E i • x := by
  obtain ⟨x,hx⟩ : ∃ x, P i x ≠ 0 := by by_contra! h; apply nz; ext y; exact h y
  refine ⟨P i x,hx,?_⟩
  rw [← eq]; exact congrArg (fun T : H →L[ℂ] H => T x) (spectral_col sp i E)

omit [CompleteSpace H] in
theorem eigen_form {x : H} {t : ℝ} (h : A x = t • x) : form A x = t*‖x‖^2 := by
  rw [form,h,real_inner_smul_right,real_inner_self_eq_norm_sq]

theorem spectral_null (sp : Resolution P) (eq : spectral P E = A) (pos : ∀ i, 0 ≤ E i)
    {x : H} (h : form A x = 0) : A x = 0 := by
  rw [← eq,spectral_form sp] at h
  have z := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (pos i) (sq_nonneg ‖P i x‖))).mp h
  rw [← eq]; change (∑ i, E i • P i) x = 0; rw [sum_vec]
  apply Finset.sum_eq_zero; intro i hi; change E i • P i x = 0
  rcases mul_eq_zero.mp (z i hi) with hz | hz
  · rw [hz,zero_smul]
  · rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hz),smul_zero]

/-- Upper and lower quadratic form bounds first imply that every vector
in the kernel of Q is annihilated by the site Hamiltonian. -/
theorem site_range (sp : Resolution P) (eq : spectral P E = A) (nz : ∀ i, P i ≠ 0)
    (adj : star Q = Q) (idem : Q*Q = Q) (hg : 0 < g)
    (lo : ∀ x, g*form Q x ≤ form A x) (hi : ∀ x, form A x ≤ top*form Q x) :
    (∀ i, 0 ≤ E i) ∧ Q*A = A := by
  have p (x : H) : 0 ≤ form A x :=
    (mul_nonneg hg.le ((projection_form adj idem x).symm ▸ sq_nonneg _)).trans (lo x)
  have pos (i : K) : 0 ≤ E i := by
    obtain ⟨x,hx,e⟩ := eigen_witness sp eq (nz i)
    have a := p x; rw [eigen_form e] at a
    exact nonneg_of_mul_nonneg_left a (pow_pos (norm_pos_iff.mpr hx) 2)
  have kill : A*(1-Q) = 0 := by
    ext x; change A ((1-Q) x) = 0
    apply spectral_null sp eq pos
    have zz : Q ((1-Q) x) = 0 := congrArg (fun F : H →L[ℂ] H => F x)
      (show Q*(1-Q) = 0 by rw [mul_sub,mul_one,idem,sub_self])
    exact le_antisymm ((hi _).trans_eq (by rw [projection_form adj idem,zz,norm_zero]; ring)) (p _)
  have sa : star A = A := by rw [← eq,sp.self]
  have left := congrArg star kill
  rw [star_mul,star_sub,star_one,adj,sa,star_zero,one_sub_mul,sub_eq_zero] at left
  exact ⟨pos,left.symm⟩

#print axioms projection_form
#print axioms spectral_null
#print axioms site_range
end RTwo
