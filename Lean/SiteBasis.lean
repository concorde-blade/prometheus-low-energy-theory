module

public import SiteBounds

public section
namespace RTwo
open ROne
variable {K H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {P : K → (H →L[ℂ] H)} {Q A : H →L[ℂ] H} {E : K → ℝ} {g top : ℝ}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

theorem site_indicator (sp : Resolution P) (eq : spectral P E = A)
    (pos : ∀ i, 0 ≤ E i) (range : Q*A = A) (adj : star Q = Q) (idem : Q*Q = Q)
    (hg : 0 < g) (lo : ∀ x, g*form Q x ≤ form A x) :
    Q = spectral P (fun i => flag (E i)) := by
  have col (i : K) : Q*P i = flag (E i) • P i := by
    have e : A * P i = E i • P i := by rw [← eq,spectral_col sp]
    rcases (pos i).eq_or_lt with hz | hp
    · rw [flag,← hz,ite_eq_right (lt_irrefl _),zero_smul]
      ext x; change Q (P i x) = 0
      have kill : A (P i x) = 0 := congrArg (fun B : H →L[ℂ] H => B x)
        (show A*P i = 0 by rw [e,← hz,zero_smul])
      have low := lo (P i x)
      rw [projection_form adj idem,form,kill,inner_zero_right] at low
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
        (nonpos_of_mul_nonpos_right low hg) (sq_nonneg _)))
    · rw [flag,ite_eq_left hp,one_smul]
      apply smul_right_injective _ hp.ne'
      change E i • (Q*P i) = E i • P i
      rw [← mul_smul_comm,← e,← mul_assoc,range]
  apply block_ext sp; intro i j
  rw [mul_assoc,mul_assoc,col,spectral_col sp]

theorem site_levels (sp : Resolution P) (eq : spectral P E = A) (nz : ∀ i, P i ≠ 0)
    (pos : ∀ i, 0 ≤ E i) (ind : Q = spectral P (fun i => flag (E i))) (kernel : Q ≠ 1)
    (lo : ∀ x, g*form Q x ≤ form A x) (hi : ∀ x, form A x ≤ top*form Q x) :
    (∃ k, E k = 0) ∧ ∀ k, E k = 0 ∨ g ≤ E k ∧ E k ≤ top := by
  constructor
  · by_contra! h
    apply kernel; rw [ind,← sp.unital]
    congr 1; funext k; exact ite_eq_left (lt_of_le_of_ne (pos k) (Ne.symm (h k)))
  · intro i; rcases (pos i).eq_or_lt with hz | hp
    · exact Or.inl hz.symm
    right
    obtain ⟨v,hv⟩ : ∃ v, P i v ≠ 0 := by by_contra! h; apply nz i; ext x; exact h x
    have x : A (P i v) = E i • P i v := by
      rw [← eq]; exact congrArg (fun B : H →L[ℂ] H => B v) (spectral_col sp i E)
    have y : Q (P i v) = (1:ℝ) • P i v := by
      have h : Q*P i = (1:ℝ) • P i := by rw [ind,spectral_col sp,flag,ite_eq_left hp]
      exact congrArg (fun B : H →L[ℂ] H => B v) h
    have l := lo (P i v); have u := hi (P i v)
    rw [eigen_form x,eigen_form y,one_mul] at l u
    have pp := pow_pos (norm_pos_iff.mpr hv) 2
    exact ⟨le_of_mul_le_mul_right l pp,le_of_mul_le_mul_right u pp⟩

/-- Both coordinates of the one-site statement are outputs. In particular
commutation of h with Q and a gap above each kernel are not extra inputs. -/
theorem site_basis [FiniteDimensional ℂ H]
    (self : star A = A) (adj : star Q = Q) (idem : Q*Q = Q) (kernel : Q ≠ 1) (hg : 0 < g)
    (lo : ∀ x, g*form Q x ≤ form A x) (hi : ∀ x, form A x ≤ top*form Q x) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H) (e : Fin (Module.finrank ℂ H) → ℝ),
      spectral (lineProj b) e = A ∧ Q = spectral (lineProj b) (fun a => flag (e a)) ∧
      (∃ a, e a = 0) ∧ ∀ a, e a = 0 ∨ g ≤ e a ∧ e a ≤ top := by
  obtain ⟨b,e,eq⟩ := finite_resolution A self
  have sp := line_resolution b
  obtain ⟨pos,range⟩ := site_range sp eq (line_ne_zero b) adj idem hg lo hi
  have ind := site_indicator sp eq pos range adj idem hg lo
  exact ⟨b,e,eq,ind,site_levels sp eq (line_ne_zero b) pos ind kernel lo hi⟩

#print axioms site_indicator
#print axioms site_levels
#print axioms site_basis
end RTwo
