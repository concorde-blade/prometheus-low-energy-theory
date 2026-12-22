module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

/- Scalar and inner-product closure of (S31)--(S33). z absorbs the small
coefficient in both estimates, including a factor 1/sqrt(g) for the error.
This file does not assume a uniform norm of the inverse of K. It also does not
construct B, a maximizing vector, or the local commutator estimates. -/
namespace Energy
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem cancellation {bv kv : H} {t : ℝ} (h : bv = t • kv) :
    t * inner ℝ bv kv = ‖bv‖^2 := by
  calc
    _ = inner ℝ bv (t • kv) := (real_inner_smul_right _ _ _).symm
    _ = _ := by rw [← h, real_inner_self_eq_norm_sq]

/-- Weighted real Hilbert-space row identity after K w = L Kv - nu w + Ev.
The equality hcollect is the adjoint identity for the column. -/
theorem row_identity {ι : Type*} (S : Finset ι) (w kw lkv ev : ι → H)
    (nu : ι → ℝ) (bv kv : H)
    (hrow : ∀ i ∈ S, kw i = lkv i - nu i • w i + ev i)
    (hcollect : (∑ i ∈ S, nu i * inner ℝ (w i) (lkv i)) = inner ℝ bv kv) :
    (∑ i ∈ S, nu i * inner ℝ (w i) (kw i)) =
      inner ℝ bv kv - (∑ i ∈ S, (nu i)^2 * ‖w i‖^2) +
      ∑ i ∈ S, nu i * inner ℝ (w i) (ev i) := by
  rw [← hcollect, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [hrow i hi, inner_add_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  ring

omit [InnerProductSpace ℝ H] in
theorem cost_lower {ι : Type*} (S : Finset ι) (w : ι → H) (nu : ι → ℝ)
    (g t k : ℝ) (hg : 0 < g) (ht : ∀ i ∈ S, g ≤ nu i)
    (hw : (∑ i ∈ S, nu i * ‖w i‖^2) = t*k) :
    g*t*k ≤ ∑ i ∈ S, (nu i)^2 * ‖w i‖^2 := by
  rw [mul_assoc, ← hw, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i hi => ?_)
  rw [← mul_assoc, pow_two (nu i)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (ht i hi) (hg.le.trans (ht i hi))) (sq_nonneg _)

theorem absorb {t z d err : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hd : 0 < d) (he : (t*err)^2 ≤ z^2*t*d^2)
    (hc : (t-1-z)*d ≤ t*err) : t ≤ 1+4*z := by
  have hsq : (2*(t*err))^2 ≤ (z*(1+t)*d)^2 := by
    nlinarith only [he, sq_nonneg (z*(1-t)*d)]
  have hlin : 2*(t*err) ≤ z*(1+t)*d := by
    by_contra! hbad
    have non : 0 ≤ z*(1+t)*d := by positivity
    nlinarith only [hsq, hbad, non]
  have hle : 2*(t-1-z) ≤ z*(1+t) := by
    apply le_of_mul_le_mul_right _ hd
    linarith only [hc, hlin]
  by_contra! hbad
  have hp := mul_pos (show 0 < 2-z by linarith only [hz1]) (sub_pos.mpr hbad)
  have hz' := mul_nonneg hz (sub_nonneg.mpr hz1)
  nlinarith only [hp, hz', hle]

theorem sharp_quotient {bv kv : H} {t z g k d err row : ℝ}
    (ht : 0 < t) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hg : 0 < g) (hk : 0 < k)
    (hmax : bv = t • kv) (hd : g*t*k ≤ d)
    (hcs : err^2 ≤ z^2*g*k*d)
    (hsquare : ‖bv‖^2 ≤ (1+z)*d + t*row)
    (hrow : row = inner ℝ bv kv - d + err) : t ≤ 1 + 4*z := by
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have he : (t*err)^2 ≤ z^2*t*d^2 := by
    have h₁ := mul_le_mul_of_nonneg_left hcs (sq_nonneg t)
    have h₂ := mul_le_mul_of_nonneg_left hd (show 0 ≤ z^2*t*d by positivity)
    nlinarith only [h₁, h₂]
  apply absorb ht.le hz hz1 hd0 he
  rw [hrow] at hsquare
  linarith only [hsquare, cancellation hmax]

#print axioms cost_lower
#print axioms row_identity
#print axioms sharp_quotient
end Energy
