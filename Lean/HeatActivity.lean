module

public import HeatTransport
public import SpinRows

public section
namespace RTwo
namespace Thermal
open ROne Symm Stats Spin
variable {J : Type*} {D : J → Type*} [∀ j, Fintype (D j)] (E : ∀ j, D j → ℝ)
  (β : ℝ) {N : ℕ} {g top : ℝ}

/-- The denominator is the local multiplicity, not a many-body dimension. -/
@[expose] noncomputable def activity (j : J) :=
  (∑ u : Excitation E j, weight β (E j u.val)) / (Fintype.card (KernelLabel E j):ℝ)

theorem activity_nn (j : J) : 0 ≤ activity E β j :=
  div_nonneg (Finset.sum_nonneg fun _ _ => (weight_pos _ _).le) (by positivity)

theorem multiplicity (good : ∀ j, ∃ a, E j a = 0) (j : J) :
    (∑ q : Fiber E j, weight β (frequency E ⟨j,q⟩)) =
    (Fintype.card (KernelLabel E j):ℝ)^2 * activity E β j := by
  have h : (0:ℝ) < Fintype.card (KernelLabel E j) := by exact_mod_cast kernel_count E good j
  rw [Fintype.sum_prod_type]
  simp only [frequency,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,activity]
  field_simp

theorem count_rows [Fintype J] (good : ∀ j, ∃ a, E j a = 0) (dim : ∀ j, Fintype.card (D j) ≤ N) :
    (∑ i, weight β (frequency E i)) ≤ (N:ℝ)^2 * ∑ j, activity E β j := by
  rw [Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_le_sum; intro j _
  rw [multiplicity E β good]
  have h : Fintype.card (KernelLabel E j) ≤ N :=
    (Fintype.card_subtype_le (fun a => E j a = 0)).trans (dim j)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) 2)
    (activity_nn E β j)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [∀ j, DecidableEq (D j)] {A Q : Op H}

theorem good_rank (j : J) (b : OrthonormalBasis (D j) ℂ H) (nn : ∀ a, 0 ≤ E j a)
    (ind : Q = spectral (lineProj b) (fun a => flag (E j a))) :
    (tr (1-Q)).re = (Fintype.card (KernelLabel E j):ℝ) := by
  have sp := line_resolution b
  rw [ind,← sp.unital,← map_sub,tr_diag,Complex.ofReal_re]
  have zero (a : D j) : 1-flag (E j a) = if E j a = 0 then (1:ℝ) else 0 := by
    rcases (nn a).eq_or_lt with h|h
    · simp [flag,← h]
    · simp [flag,h,h.ne']
  simp only [Pi.sub_apply,zero]
  rw [← Finset.sum_filter,Finset.sum_subtype _ (p:=fun a => E j a = 0) (by simp) (fun _ => (1:ℝ))]
  · simp [KernelLabel]
  · infer_instance

theorem activity_trace (j : J) (b : OrthonormalBasis (D j) ℂ H) (nn : ∀ a, 0 ≤ E j a)
    (eigen : spectral (lineProj b) (E j) = A) (ind : Q = spectral (lineProj b) (fun a => flag (E j a))) :
    (tr (Q*heat A β)).re / (tr (1-Q)).re = activity E β j := by
  have sp := line_resolution b
  rw [good_rank E j b nn ind,ind,← eigen,heat,real_of_resolution sp,sp.multiply,tr_diag,Complex.ofReal_re]
  unfold activity
  simp only [flag,ite_mul,one_mul,zero_mul,Function.comp_apply]
  rw [← Finset.sum_filter,Finset.sum_subtype _ (p:=fun a => 0 < E j a) (by simp) (fun a => weight β (E j a))]

#print axioms count_rows
#print axioms good_rank
#print axioms activity_trace
end Thermal
end RTwo
