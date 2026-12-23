module

public import ResetRatio

public section
namespace RTwo
namespace SiteReset
open Spin Symm Mixing Thermal ROne ImageUnits Stats
variable {J H : Type*} {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (E : ∀ j, D j → ℝ)
  (sep : OffSite φ) [Fintype J] [DecidableEq J] (good : ∀ j, ∃ a, E j a = 0)
  (nn : ∀ j a, 0 ≤ E j a) {β : ℝ}

omit [DecidableEq J] [∀ j, DecidableEq (D j)] in
theorem product_positive (β b : ℝ) : 0 < priceProduct (activity E) β b :=
  Finset.prod_pos fun j _ => add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (activity_nn E β j) (weight_pos _ _).le)

variable [FiniteDimensional ℂ H] [Nontrivial H]
include sep nn good in
theorem free_ratio (q : ℝ) (hb : 0 ≤ β) :
    let A := shifted (unperturbed φ E) q
    let P := corner (bad φ E) Finset.univ
    0 < restricted A P β ∧ partition A β / restricted A P β = ∏ j, (1+activity E β j) := by
  let A := shifted (unperturbed φ E) q
  let P := corner (bad φ E) Finset.univ
  have adj : star A = A := shifted_self (bare_adj φ E) q
  have k := reset_kraus φ E sep good nn
  have p := kernel_corner φ E sep
  have pos := (corner_pos k p.1 p.2 adj β).2
  have lo := lower φ E sep good nn (B:=0) (star_zero _) q hb (b:=0) (by
    intro x ψ; simp only [insertPrice,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,le_refl])
  have hi := upper φ E sep good nn (B:=0) (star_zero _) q β 0
  simp only [add_zero,changeMean,mul_zero,sub_self,zero_mul] at hi lo
  have le := (Real.log_le_log_iff (div_pos (partition_pos adj β) pos) (product_positive E β 0)).mp hi
  have eq := le_antisymm le lo
  have w : Thermal.weight β 0 = 1 := by simp [Thermal.weight]
  refine ⟨pos,?_⟩; simpa only [priceProduct,w,mul_one] using eq

#print axioms free_ratio
end SiteReset
end RTwo
