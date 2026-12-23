module

public import ResetEntropy

public section
namespace RTwo
namespace Mixing
open Thermal
variable {I J X : Type*} [Fintype I] [Fintype J] [Fintype X] {z u v β : ℝ}
  {p e : I → ℝ} {f h : J → ℝ} {d c : X → ℝ} {m : X → I → J → ℝ}

@[expose] noncomputable def boltz (β z : ℝ) (e : I → ℝ) (i : I) := z⁻¹ * Thermal.weight β (e i)
@[expose] noncomputable def tariff (β : ℝ) (c d : X → ℝ) := ∑ x, Thermal.weight β (c x)/d x

omit [Fintype I] in
theorem boltz_pos (β : ℝ) (hz : 0 < z) (e : I → ℝ) (i : I) : 0 < boltz β z e i :=
  mul_pos (inv_pos.mpr hz) (weight_pos _ _)

theorem tariff_pos [Nonempty X] (β : ℝ) (c : X → ℝ) (hd : ∀ x, 0 < d x) : 0 < tariff β c d :=
  Finset.sum_pos (fun x _ => div_pos (weight_pos _ _) (hd x)) Finset.univ_nonempty

theorem boltz_sum (hz : 0 < z) (sz : (∑ i, Thermal.weight β (e i)) = z) : ∑ i, boltz β z e i = 1 := by
  unfold boltz; rw [← Finset.mul_sum,sz,inv_mul_cancel₀ hz.ne']

theorem log_mean (hz : 0 < z) (one : ∑ i, p i = 1) (e : I → ℝ) (β : ℝ) :
    (∑ i, p i * Real.log (boltz β z e i)) = -Real.log z - β*∑ i, p i*e i := by
  have eq (i) : Real.log (boltz β z e i) = -Real.log z-β*e i := by
    rw [boltz,Real.log_mul (inv_ne_zero hz.ne') (weight_pos _ _).ne',Real.log_inv,Thermal.weight,Real.log_exp]; ring
  simp only [eq,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,one,one_mul]
  rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring

theorem event_log_mean (hv : 0 < v) (one : ∑ x, d x = 1) (c : X → ℝ) (β : ℝ)
    {a : X → ℝ} (ap : ∀ x, 0 < a x) :
    (∑ x, d x * Real.log (boltz β v c x / a x)) + (∑ x, d x * Real.log (a x)) =
      -Real.log v - β*∑ x, d x*c x := by
  rw [← log_mean hv one c β,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  rw [← mul_add,Real.log_div (boltz_pos β hv c x).ne' (ap x).ne',sub_add_cancel]

set_option maxHeartbeats 500000 in
/-- Scalar upper variational bound. The cost c may have either sign.
No many-body lower gap and no assumption of an invariant full P block. -/
theorem log_cost [Nonempty X] (b : Balanced m d h) (hz : 0 < z) (hu : 0 < u)
    (sz : (∑ i, Thermal.weight β (e i)) = z) (su : (∑ j, h j*Thermal.weight β (f j)) = u) (c : X → ℝ) :
    let p := boltz β z e
    Real.log z - Real.log u ≤ Real.log (tariff β c d) + β *
      ((∑ j, output m p j*f j) + (∑ x, events m p x*c x) - ∑ i, p i*e i) := by
  let p := boltz β z e
  let q := boltz β u f
  let v := tariff β c d
  let r := fun x => boltz β v c x / d x
  have hv : 0 < v := tariff_pos β c b.1
  have np (i) : 0 < p i := boltz_pos _ hz _ _
  have nq (j) : 0 < q j := boltz_pos _ hu _ _
  have nr (x) : 0 < r x := div_pos (boltz_pos _ hv _ _) (b.1 x)
  have op : (∑ i, p i) = 1 := boltz_sum hz sz
  have oq : (∑ j, h j*q j) = 1 := by
    simp only [q,boltz,mul_left_comm (h _) u⁻¹,← Finset.mul_sum,su,inv_mul_cancel₀ hu.ne']
  have or' : (∑ x, r x) = 1 := by
    simp only [r,boltz,mul_div_assoc,← Finset.mul_sum]; exact inv_mul_cancel₀ hv.ne'
  obtain ⟨ev,out⟩ := normalized b op
  have k := cross_cost b (fun i => (np i).le) op (fun j => (nq j).le) (fun x => (nr x).le)
    oq.le or' (fun x _ j _ => ⟨nr x,nq j⟩)
  have a := event_log_mean hv ev c β b.1
  have w := log_mean hu out f β
  have t := log_mean hz op e β
  unfold entropy at k; dsimp only [r,q,p,v] at k a w t ⊢
  linarith only [k,a,w,t]

#print axioms log_mean
#print axioms log_cost
end Mixing
end RTwo
