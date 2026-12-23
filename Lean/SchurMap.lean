module

public import PowerBill

public section
namespace RTwo
namespace Ramp
open Symm
variable {K H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : K → Op H} (sp : Resolution P) {F L : ℝ → ℝ → ℝ} {r s : ℝ}

/-- A real Schur kernel in a finite spectral resolution, with no ordering
or multiplicity restrictions on its labels. -/
@[expose] noncomputable def act (P : K → Op H) (e : K → ℝ) (F : ℝ → ℝ → ℝ) (X : Op H) :=
  ∑ i, ∑ j, F (e i) (e j) • (P i * X * P j)

@[expose] def Costs (P : K → Op H) (F : ℝ → ℝ → ℝ) (r : ℝ) :=
  ∀ (e : K → ℝ) (X : Op H), ‖act P e F X‖ ≤ r * ‖X‖

omit [CompleteSpace H] in
theorem split_act (e : K → ℝ) (f g : ℝ → ℝ) (X : Op H) :
    act P e (fun x y => f x * g y) X = spectral P (f ∘ e) * X * spectral P (g ∘ e) := by
  change _ = (∑ i, f (e i) • P i) * X * (∑ j, g (e j) • P j)
  rw [act,Finset.sum_mul,Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]; simp only [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (f (e i))]

include sp in
theorem diag_le {m : ℝ} (hm : 0 < m) {f : K → ℝ} (h : ∀ k, 0 ≤ f k ∧ f k ≤ m) :
    ‖spectral P f‖ ≤ m := by
  have bound := sp.contract (fun k => f k / m) (fun k => div_nonneg (h k).1 hm.le)
    (fun k => (div_le_one hm).mpr (h k).2)
  have eq : m • spectral P (fun k => f k/m) = spectral P f := by
    change m • (∑ i, (f i/m) • P i) = ∑ i, f i • P i
    rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro k _
    rw [smul_smul,mul_div_cancel₀ _ hm.ne']
  rw [← eq,norm_smul,Real.norm_of_nonneg hm.le]; exact mul_le_of_le_one_right hm.le bound

include sp in
theorem separated {f g : ℝ → ℝ} (hr : 0 < r) (hs : 0 < s)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ r) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ s) :
    Costs P (fun x y => f x * g y) (r*s) := by
  intro e X; rw [split_act,mul_right_comm]
  have l := diag_le sp hr (f:=f ∘ e) (fun k => hf (e k))
  have u := diag_le sp hs (f:=g ∘ e) (fun k => hg (e k))
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right l (norm_nonneg _))) u (norm_nonneg _) (by positivity))

omit [CompleteSpace H] in
theorem Costs.add (a : Costs P F r) (b : Costs P L s) : Costs P (fun x y => F x y + L x y) (r+s) := by
  intro e X; simp only [act,add_smul,Finset.sum_add_distrib,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (a e X) (b e X))

omit [CompleteSpace H] in
theorem Costs.mul (a : Costs P F r) {t : ℝ} (ht : 0 ≤ t) : Costs P (fun x y => t * F x y) (t*r) := by
  intro e X; simp only [act,mul_smul,← Finset.smul_sum,norm_smul,Real.norm_of_nonneg ht,mul_assoc]
  exact mul_le_mul_of_nonneg_left (a e X) ht

omit [CompleteSpace H] in
theorem Costs.relabel (a : Costs P F r) (f : ℝ → ℝ) : Costs P (fun x y => F (f x) (f y)) r :=
  fun e X => a (f ∘ e) X

include sp in
theorem Costs.swap (a : Costs P F r) : Costs P (fun x y => F y x) r := by
  intro e X
  have h : act P e (fun x y => F y x) X = star (act P e F (star X)) := by
    unfold act; rw [Finset.sum_comm]
    simp only [star_sum,star_smul,star_trivial,star_mul,star_star,sp.adj,mul_assoc]
  rw [h,norm_star (act P e F (star X))]
  exact (a _ _).trans_eq (by rw [norm_star X])

#print axioms separated
#print axioms Costs.add
#print axioms Costs.swap
end Ramp
end RTwo
