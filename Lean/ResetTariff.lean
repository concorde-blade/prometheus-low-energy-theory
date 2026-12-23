module

public import ResetMarginal

public section
namespace RTwo
namespace SiteReset
open Spin Symm Mixing Thermal ROne ImageUnits Stats
variable {J H : Type*} {D : J → Type*} [∀ j, Fintype (D j)]
  (E : ∀ j, D j → ℝ) [Fintype J] [DecidableEq J]

@[expose] noncomputable def amount (b : ℝ) (x : Pattern E) :=
  ∑ j, (level E j (x j) + b * indicator E j (x j))

@[expose] noncomputable def priceProduct (w : ℝ → J → ℝ) (β b : ℝ) :=
  ∏ j, (1 + w β j * Thermal.weight β b)

omit [Fintype J] [DecidableEq J] in
theorem local_price (β b : ℝ) (j : J) :
    (∑ y, Thermal.weight β (level E j y + b*indicator E j y) / copies E j y) =
      1 + activity E β j * Thermal.weight β b := by
  rw [Fintype.sum_option]
  have hz : Thermal.weight β 0 = 1 := by simp [Thermal.weight]
  simp only [level,indicator,mul_zero,add_zero,hz,copies_none,div_one,mul_one,copies_some,
    weight_add,activity,← Finset.sum_div,← Finset.sum_mul]
  ring

theorem product_formula (β b : ℝ) : tariff β (amount E b) (count E) = priceProduct (activity E) β b := by
  let f := fun (j : J) (y : Outcome E j) => Thermal.weight β (level E j y + b*indicator E j y) / copies E j y
  have id (x : Pattern E) : (∏ j, f j (x j)) = Thermal.weight β (amount E b x) / count E x := by
    unfold f; rw [Finset.prod_div_distrib,count,amount]
    simp only [Thermal.weight,Finset.mul_sum,Real.exp_sum]
  have e := Fintype.prod_sum f
  simp_rw [id] at e
  rw [tariff,← e,priceProduct]; exact Finset.prod_congr rfl (fun j _ => local_price E β b j)

omit [DecidableEq J] [∀ j, Fintype (D j)] in
theorem amount_split (b : ℝ) (x : Pattern E) :
    amount E b x = (∑ j, level E j (x j)) + b * ∑ j, indicator E j (x j) := by
  rw [amount,Finset.sum_add_distrib,Finset.mul_sum]

variable [∀ j, DecidableEq (D j)] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (sep : OffSite φ)

include sep in
theorem amount_mean (nn : ∀ j a, 0 ≤ E j a) (ρ : Op H) (b : ℝ) :
    (∑ x, law (event φ E) ρ x * amount E b x) =
      (tr ((∑ j, diag (φ j) (E j))*ρ)).re + b*defectMass ρ (bad φ E) := by
  simp only [amount,Finset.mul_sum,mul_add,mul_left_comm _ b]
  rw [Finset.sum_comm]; simp only [Finset.sum_add_distrib]
  rw [Finset.sum_mul,map_sum,Complex.re_sum,
    defectMass,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro j _
    rw [marginal φ E sep ρ j (level E j),level_sum φ E nn]
  · apply Finset.sum_congr rfl; intro j _
    rw [← Finset.mul_sum,marginal φ E sep ρ j (indicator E j),indicator_sum]

#print axioms product_formula
#print axioms amount_mean
end SiteReset
end RTwo
