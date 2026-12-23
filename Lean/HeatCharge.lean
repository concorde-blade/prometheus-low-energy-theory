module

public import HeatForms

public section
namespace RTwo
namespace Thermal
open ROne Symm Stats
variable {H J K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [Fintype J] [Fintype K] {W ρ : Op H} {P : K → Op H}
  {r : J → Op H} {e : K → J → ℝ} {g top δ C rate : ℝ} {a : ℕ} {z : Schedule C a rate}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

@[expose] noncomputable def defectMass (ρ : Op H) (Q : J → Op H) := ∑ j, (tr (Q j * ρ)).re
@[expose] noncomputable def chargeCost (z : Schedule C a rate) (g top : ℝ) :=
  (1+z.total*Real.exp z.total)*(2*top)/g

theorem chargeCost_nn (z : Schedule C a rate) (hg : 0 ≤ g) (ht : 0 ≤ top) :
    0 ≤ chargeCost z g top := by have := z.total_nonneg; unfold chargeCost; positivity

/-- S47, probability rather than the stronger one-sided trace norm. No
inverse-temperature polynomial: use the averaged S7, not the S8 cutoff. -/
theorem charge (sp : Resolution P) (hg : 0 < g) (gt : g ≤ top)
    (bands : ∀ k j, e k j = 0 ∨ g ≤ e k j ∧ e k j ≤ top) (s : density ρ)
    (guarded : SourceGuard z g δ P e r W) :
    defectMass (W*ρ*star W) (Resolution.flags P e) ≤ chargeCost z g top * bill ρ r := by
  obtain ⟨hd,hd',size,cmp⟩ := guarded
  let M := fun j => siteH P e j + g • ((1:Op H)-Resolution.flags P e j)
  let Q := Resolution.flags P e
  let F := ∑ j, star (r j)*M j*r j
  let L := star W*(∑ j, Q j)*W
  let u := z.total*Real.exp z.total
  have hu : 0 ≤ u := mul_nonneg z.total_nonneg (Real.exp_pos _).le
  have bnd (ψ) : form L ψ ≤ ((1+u*δ)/g) * form F ψ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hg,mul_comm,dress_form]
    apply (count_cost sp hg bands (W ψ)).trans
    rw [linear_forms (fun j => star (r j)*M j*r j)]
    simp only [dress_form]
    simp only [form,real_inner_eq_re_inner ℂ]
    exact cmp ψ
  have id : defectMass (W*ρ*star W) Q = (tr (ρ*L)).re := by
    rw [show tr (ρ*L) = tr ((∑ j, Q j)*(W*ρ*star W)) from (trace_pull W ρ _).symm,
      Finset.sum_mul,map_sum,Complex.re_sum]; rfl
  rw [id]
  apply (expect_le s bnd).trans
  have price : (tr (ρ*F)).re ≤ 2*top*bill ρ r := bill_of_forms ρ (metric_cost sp hg gt bands) size
  apply (mul_le_mul_of_nonneg_left price (by positivity : 0 ≤ (1+u*δ)/g)).trans
  have h := add_le_add (le_refl (1:ℝ)) (mul_le_of_le_one_right hu hd')
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h hg.le)
    (mul_nonneg (mul_nonneg (by norm_num) (hg.le.trans gt)) (bill_nonneg ρ r))).trans_eq
  unfold chargeCost u; ring

#print axioms charge
end Thermal
end RTwo
