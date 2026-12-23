module

public import HeatActivity
public import SourceGuard

public section
namespace RTwo
namespace Thermal
open ROne Symm Stats
variable {H I J K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]
  {A B ρ : Op H} {P : K → Op H} {e : K → J → ℝ} {g top c : ℝ}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

theorem tr_form (b : OrthonormalBasis I ℂ H) (v : I → ℝ) (A : Op H) :
    (tr (spectral (lineProj b) v*A)).re = ∑ i, v i * form A (b i) := by
  rw [tr_pair,Complex.re_sum]
  simp only [form,real_inner_eq_re_inner ℂ,Complex.re_ofReal_mul]; rfl

theorem expect_le (s : density ρ) (ineq : ∀ ψ, form A ψ ≤ c * form B ψ) :
    (tr (ρ*A)).re ≤ c*(tr (ρ*B)).re := by
  obtain ⟨b,v,rfl,nn,_⟩ := s.decompose
  rw [tr_form,tr_form,Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  rw [mul_left_comm c]; exact mul_le_mul_of_nonneg_left (ineq _) (nn i)

omit [FiniteDimensional ℂ H] in
theorem trace_pull (W ρ A : Op H) : tr (A*(W*ρ*star W)) = tr (ρ*(star W*A*W)) := by
  rw [← mul_assoc,← mul_assoc,cycle _ (star W),← mul_assoc,← mul_assoc,cycle _ ρ]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem linear_forms (A : J → Op H) (x : H) : form (∑ j, A j) x = ∑ j, form (A j) x := by
  simp only [form,sum_vec,inner_sum]

omit [FiniteDimensional ℂ H] in
theorem count_cost (sp : Resolution P) (hg : 0 < g)
    (bands : ∀ k j, e k j = 0 ∨ g ≤ e k j ∧ e k j ≤ top) (x : H) :
    g*form (∑ j, Resolution.flags P e j) x ≤ form (∑ j, siteH P e j) x := by
  rw [linear_forms,linear_forms,Finset.mul_sum]
  apply Finset.sum_le_sum; intro j _
  rw [Resolution.flags,siteH,spectral_form sp,spectral_form sp,Finset.mul_sum]
  apply Finset.sum_le_sum; intro k _; rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rcases bands k j with h | h
  · simp [h,flag]
  · simpa [flag,hg.trans_le h.1] using h.1

omit [Fintype J] [FiniteDimensional ℂ H] in
theorem metric_cost (sp : Resolution P) (hg : 0 < g) (gt : g ≤ top)
    (bands : ∀ k j, e k j = 0 ∨ g ≤ e k j ∧ e k j ≤ top) (j : J) :
    ‖siteH P e j + g • ((1:Op H)-Resolution.flags P e j)‖ ≤ top := by
  have nn (k) (i) : 0 ≤ e k i := (bands k i).elim (fun h => h.ge) (fun h => hg.le.trans h.1)
  rw [← physical_mass sp e g nn]
  change ‖siteH P (fun k i => metric g (e k i)) j‖ ≤ top
  apply site_bound sp (hg.trans_le gt)
  · intro k i; exact metric_nonneg hg.le _
  · intro k i; rcases bands k i with h|h
    · simpa [metric,h] using gt
    · simpa [metric,hg.trans_le h.1,(hg.trans_le h.1).ne'] using h.2

theorem bill_of_forms (ρ : Op H) {M r : J → Op H}
    (mass : ∀ j, ‖M j‖ ≤ top) (size : ∀ j, ‖r j‖ ≤ 2) :
    (tr (ρ * ∑ j, star (r j)*M j*r j)).re ≤ 2*top*bill ρ r := by
  rw [Finset.mul_sum,map_sum,Complex.re_sum,bill,Finset.mul_sum]
  apply Finset.sum_le_sum; intro j _
  rw [← mul_assoc,cycle _ (r j),← mul_assoc,mul_comm (2*top)]
  apply (Complex.re_le_norm _).trans; apply (trace_test _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nn _)
  apply (norm_mul_le _ _).trans; rw [norm_star (r j)]
  exact mul_le_mul (size j) (mass j) (norm_nonneg _) (by norm_num)

#print axioms expect_le
#print axioms count_cost
#print axioms metric_cost
#print axioms bill_of_forms
end Thermal
end RTwo
