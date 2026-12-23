module

public import SchurMap

public section
namespace RTwo
namespace Ramp
open Symm Filter Topology
variable {K H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : K → Op H} (sp : Resolution P) {F : ℝ → ℝ → ℝ} {r s : ℝ}

omit [CompleteSpace H] in
theorem Costs.increase (a : Costs P F r) (h : r ≤ s) : Costs P F s :=
  fun e X => (a e X).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

omit [CompleteSpace H] in
theorem Costs.limit {f : ℕ → ℝ → ℝ → ℝ} (a : ∀ n, Costs P (f n) r)
    (lim : ∀ x y, Tendsto (fun n => f n x y) atTop (𝓝 (F x y))) : Costs P F r := by
  intro e X
  have h : Tendsto (fun n => act P e (f n) X) atTop (𝓝 (act P e F X)) := by
    unfold act; apply tendsto_finsetSum; intro i _; apply tendsto_finsetSum; intro j _
    exact (lim _ _).smul tendsto_const_nhds
  exact le_of_tendsto h.norm (Eventually.of_forall (fun n => a n e X))

@[expose] noncomputable def partialKernel (F : ℝ → ℝ → ℝ) (a b : ℝ → ℝ) (n : ℕ) (x y : ℝ) :=
  F x y * (1 - (a x * b y)^n)

omit [CompleteSpace H] in
theorem expansion (a b f g : ℝ → ℝ) (eq : ∀ x y, F x y * (1 - a x * b y) = f x * g y)
    (n : ℕ) : partialKernel F a b (n+1) = fun x y => partialKernel F a b n x y +
      (f x * a x ^ n) * (g y * b y ^ n) := by
  funext x y; unfold partialKernel
  rw [show f x * a x ^ n * (g y * b y ^ n) = f x * g y * (a x * b y)^n by rw [mul_pow]; ring,
    ← eq,pow_succ]; ring

omit [CompleteSpace H] in
theorem pointwise (a b : ℝ → ℝ) (h : ∀ x y, F x y ≠ 0 → 0 ≤ a x * b y ∧ a x * b y < 1)
    (x y : ℝ) : Tendsto (fun n => partialKernel F a b n x y) atTop (𝓝 (F x y)) := by
  by_cases z : F x y = 0
  · simp only [partialKernel,z,zero_mul]; exact tendsto_const_nhds
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (h x y z).1 (h x y z).2
  simpa only [partialKernel,sub_zero,mul_one] using
    (((tendsto_const_nhds (x:=1)).sub lim).const_mul (F x y))

include sp in
/-- The limit is taken for fixed P. No uniform bound on geometric ratios
away from one is required, only summable separated-term prices. -/
theorem series_cost (a b f g : ℝ → ℝ) (u v : ℕ → ℝ)
    (ratio : ∀ x y, F x y ≠ 0 → 0 ≤ a x * b y ∧ a x * b y < 1)
    (eq : ∀ x y, F x y * (1 - a x * b y) = f x * g y)
    (pu : ∀ n, 0 < u n) (pv : ∀ n, 0 < v n)
    (left : ∀ n x, 0 ≤ f x * a x^n ∧ f x * a x^n ≤ u n)
    (right : ∀ n y, 0 ≤ g y * b y^n ∧ g y * b y^n ≤ v n)
    (c : ℝ) (hc : 0 ≤ c) (bill : ∀ n, u n * v n ≤ c * price n ^ 2) : Costs P F (2*c) := by
  have part (n : ℕ) : Costs P (partialKernel F a b n) (c * ∑ i ∈ Finset.range n, price i ^ 2) := by
    induction n with
    | zero => intro e X; simp [act,partialKernel]
    | succ n ih =>
      have cost := separated sp (f:=fun x => f x * a x^n) (g:=fun y => g y * b y^n)
        (pu n) (pv n) (left n) (right n)
      rw [expansion a b f g eq n,Finset.sum_range_succ,mul_add]
      exact ih.add (cost.increase (bill n))
  apply Costs.limit (f:=partialKernel F a b) _ (pointwise a b ratio)
  intro n; apply (part n).increase; rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left (price_sum n) hc

#print axioms Costs.limit
#print axioms series_cost
end Ramp
end RTwo
