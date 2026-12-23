module

public import LastRatio

public section
namespace RTwo
namespace Thermal
open ROne Symm Relay SiteReset

/-- Each of the following constants uses uniform parameters alone. -/
@[expose] noncomputable def driftFactor (u : Uniform) (vol top : ℝ) :=
  let z := chooseSchedule vol u.d u.g top u.ht
  flowFee z vol u.d*(u.finalCost*Real.exp z.b)

@[expose] noncomputable def heatRate (u : Uniform) (vol top c : ℝ) :=
  tailPrice vol u.d top c (driftFactor u vol top)

@[expose] noncomputable def remainder (u : Uniform) (vol top c : ℝ) (N : ℕ) :=
  let z := chooseSchedule vol u.d u.g top u.ht
  4*heatRate u vol top c*transportCost z u.d vol u.g top*(N:ℝ)^2

theorem heatRate_nn (u : Uniform) (vol : ℝ) {top c : ℝ} (ht : 0 ≤ top) (hc : 0 ≤ c) :
    0 ≤ heatRate u vol top c := tail_nn _ _ ht hc _

theorem remainder_nn (u : Uniform) {vol top c : ℝ} (hv : 0 ≤ vol) (ht : 0 ≤ top) (hc : 0 ≤ c) (N : ℕ) :
    0 ≤ remainder u vol top c N :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (heatRate_nn _ _ ht hc))
    (transportCost_nonneg _ _ _ hv ht)) (sq_nonneg _)

variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {A : Op H} {Q : J → Op H} {w : ℝ → J → ℝ} {k : ℕ}

theorem before_zero (eq : ∀ β, 0 ≤ β → 0 < restricted A (corner Q Finset.univ) β ∧
    partition A β / restricted A (corner Q Finset.univ) β = ∏ j, (1+w β j))
    (hk : 2 ≤ k) (p : ℕ) (C R a m : ℝ) : Before A 1 Q w k p 0 C R a m := by
  intro β hb; obtain ⟨pos,e⟩ := eq β hb
  have z : (0:ℝ)^k = 0 := zero_pow (by omega)
  simp only [one_mul,star_one,mul_one,e,z,mul_zero,zero_mul,neg_zero,add_zero,
    priceProduct,Thermal.weight,Real.exp_zero,le_refl,and_true]
  exact pos

#print axioms before_zero
#print axioms remainder_nn
end Thermal
end RTwo
