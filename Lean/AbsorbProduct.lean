module

public import AbsorbSite

public section
namespace RTwo
namespace Thermal
open ROne Symm Relay SiteReset Spin
variable {J : Type*} {D : J → Type*} [∀ j, Fintype (D j)] {β l a c R m s g top : ℝ} {p k N : ℕ}

/-- The activation bound uses only the local multiplicity, even for a
macroscopically degenerate kernel. -/
theorem activity_bound (E : ∀ j, D j → ℝ) (good : ∀ j, ∃ a, E j a = 0)
    (dim : ∀ j, Fintype.card (D j) ≤ N) (bands : ∀ j u, E j u = 0 ∨ g ≤ E j u ∧ E j u ≤ top)
    (hb : 0 ≤ β) (j : J) : 0 ≤ activity E β j ∧ activity E β j ≤ N*weight β g := by
  have k : (1:ℝ) ≤ Fintype.card (KernelLabel E j) := by
    exact_mod_cast (show 1 ≤ Fintype.card (KernelLabel E j) from kernel_count E good j)
  have d : Fintype.card (Excitation E j) ≤ N :=
    (Fintype.card_subtype_le (fun a => 0 < E j a)).trans (dim j)
  refine ⟨activity_nn E β j,?_⟩
  apply (div_le_self (Finset.sum_nonneg (fun _ _ => (weight_pos _ _).le)) k).trans
  have u (a : Excitation E j) : weight β (E j a.val) ≤ weight β g :=
    weight_anti hb ((bands j a.val).resolve_left a.property.ne').1
  apply (Finset.sum_le_sum (fun i _ => u i)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr d) (weight_pos _ _).le

variable [Fintype J] {w : ℝ → J → ℝ} (nn : ∀ j, 0 ≤ w β j)
include nn

theorem log_prices (d : ℝ) : Real.log (priceProduct w β d) = ∑ j, Real.log (1+w β j*weight β d) :=
  Real.log_prod (fun j _ => (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (nn j) (weight_pos β d).le)).ne')

theorem positive_prices (d : ℝ) : 0 < priceProduct w β d :=
  Finset.prod_pos (fun j _ => add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (nn j) (weight_pos _ _).le))

theorem price_anti (hb : 0 ≤ β) {d e : ℝ} (le : d ≤ e) : priceProduct w β e ≤ priceProduct w β d :=
  by
    rw [← Real.log_le_log_iff (positive_prices nn e) (positive_prices nn d),log_prices nn,log_prices nn]
    apply Finset.sum_le_sum; intro j _
    exact Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (nn j) (weight_pos _ _).le))
      (add_le_add_right (mul_le_mul_of_nonneg_left (weight_anti hb le) (nn j)) _)

theorem absorb_product (hb : 1 ≤ β) (hl : 0 ≤ l) (lt : l ≤ 1) (hk : p+1 ≤ k)
    (hr : 0 ≤ R) (hm : 0 ≤ m) (hs : allowance p N a c R m ≤ s) (small : s*l ≤ g)
    (bound : ∀ j, w β j ≤ N*weight β g) :
    Real.log (priceProduct w β (-(2*(c*l)))) +
      m*β*l^k*(1+β)^p*Real.exp (a*(β*l))*(∑ j, w β j) ≤ Real.log (priceProduct w β (-(s*l))) := by
  rw [log_prices nn,log_prices nn,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => absorb_site hb hl lt hk hr hm hs small (nn j) (bound j)

#print axioms activity_bound
#print axioms price_anti
#print axioms absorb_product
end Thermal
end RTwo
