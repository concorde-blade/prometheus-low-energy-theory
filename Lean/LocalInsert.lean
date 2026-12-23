module

public import LocalTerms

public section
namespace RTwo
namespace SiteReset
open Spin Symm Mixing Thermal ROne ImageUnits Stats
variable {J H : Type*} {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (E : ∀ j, D j → ℝ)
  (sep : OffSite φ) {S : Finset J} {B P : Op H}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

omit [CompleteSpace H] in
theorem abs_form (A : Op H) (v : H) : |form A v| ≤ ‖A‖*‖v‖^2 := by
  apply (abs_real_inner_le_norm v (A v)).trans
  exact (mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _)).trans_eq (by ring)

theorem mass_form (a : star P = P) (i : P*P = P) (v : H) : form P v = ‖P v‖^2 := by
  simpa only [a,i] using squares_one P v

theorem sandwich_cost (a : star P = P) (i : P*P = P) (B : Op H) (v : H) :
    |form (P*B*P) v| ≤ ‖B‖*form P v := by
  have h := dress_form B P v; rw [a] at h
  rw [h,mass_form a i]; exact abs_form B _

theorem insert_norm {I : Type*} [Fintype I] (V : I → Op H) (tot : ∑ i, V i*star (V i) = P)
    (B : Op H) (v : H) : |form (∑ i, V i*B*star (V i)) v| ≤ ‖B‖*form P v := by
  rw [← tot,linear_forms,linear_forms,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans; apply Finset.sum_le_sum; intro j _
  have h := dress_form B (star (V j)) v; rw [star_star] at h
  rw [h,squares_one]; exact abs_form B _

omit [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] in
theorem indicator_nn (x : Pattern E) (j : J) : 0 ≤ indicator E j (x j) := by
  cases x j <;> simp [indicator]

omit [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] in
theorem touched_count {x : Pattern E} (hit : ¬clean E S x) : 1 ≤ ∑ j ∈ S, indicator E j (x j) := by
  unfold clean at hit; push Not at hit
  obtain ⟨j,m,t⟩ := hit
  have e : indicator E j (x j) = 1 := by cases h : x j with
    | none => exact (t h).elim
    | some _ => rfl
  rw [← e]; exact Finset.single_le_sum (f:=fun i => indicator E i (x i)) (fun i _ => indicator_nn E x i) m

variable [Fintype J] [DecidableEq J] (good : ∀ j, ∃ a, E j a = 0) (nn : ∀ j a, 0 ≤ E j a)
include sep good nn

/-- The cost is zero for a clean pattern, independent of the number of copies.
The other patterns are charged only on sites in the support. -/
theorem insert_change (h : remote φ E S B) (x : Pattern E) (ψ : H) :
    let P := corner (bad φ E) Finset.univ
    form (insertPrice (string φ E) x B) ψ - form (P*B*P) ψ ≤
      2*‖B‖*(∑ j ∈ S, indicator E j (x j))*form P ψ := by
  let P := corner (bad φ E) Finset.univ
  obtain ⟨a,i⟩ := kernel_corner φ E sep
  have f : 0 ≤ form P ψ := (mass_form a i ψ).symm ▸ sq_nonneg _
  have g : 0 ≤ ∑ j ∈ S, indicator E j (x j) := Finset.sum_nonneg (fun j _ => indicator_nn E x j)
  dsimp only
  by_cases hx : clean E S x
  · rw [insert_clean φ E sep good nn h hx,sub_self]
    exact mul_nonneg (by positivity) f
  · have u := insert_norm _ (string_finish φ E sep good nn x) B ψ
    have v := sandwich_cost a i B ψ
    apply (le_abs_self _).trans; apply (abs_sub _ _).trans; apply (add_le_add u v).trans
    rw [← add_mul,← two_mul]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (touched_count E hx)) f

#print axioms insert_norm
#print axioms insert_change
end SiteReset
end RTwo
