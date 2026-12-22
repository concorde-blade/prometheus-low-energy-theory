module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity

public section

/- Conditional steps from S9--S16. The geometry of the clusters and the
propagation estimates must still be supplied to apply these lemmas. -/
namespace Transport
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ι : Type*}

/-- Orthogonality of the residual on a single cluster with unequal energy weights. -/
theorem orthogonal (S : Finset ι) (w : ι → ℝ) (v : ι → H) (z a : H)
    (ha : (∑ i ∈ S, w i) • a = ∑ i ∈ S, w i • v i) :
    (∑ i ∈ S, w i * inner ℝ (v i) z) = (∑ i ∈ S, w i) * inner ℝ a z := by
  rw [← real_inner_smul_left, ha, sum_inner]
  exact Finset.sum_congr rfl (fun i _ => (real_inner_smul_left (v i) z (w i)).symm)

/-- The weighted orthogonal projection is contractive with constant one. -/
theorem metric_contract (S : Finset ι) (w : ι → ℝ) (v : ι → H) (a : H)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (ha : (∑ i ∈ S, w i) • a = ∑ i ∈ S, w i • v i) :
    (∑ i ∈ S, w i) * ‖a‖^2 ≤ ∑ i ∈ S, w i * ‖v i‖^2 := by
  have h₁ := orthogonal S w v a a ha
  rw [real_inner_self_eq_norm_sq] at h₁
  have h₂ : (∑ i ∈ S, w i * ‖v i - a‖^2) =
      (∑ i ∈ S, w i * ‖v i‖^2) - 2 * (∑ i ∈ S, w i * inner ℝ (v i) a) +
        (∑ i ∈ S, w i) * ‖a‖^2 := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [norm_sub_sq_real]; ring
  have h₃ : 0 ≤ ∑ i ∈ S, w i * ‖v i - a‖^2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  linarith only [h₁, h₂, h₃]

variable {A : Type*} [Ring A]
/-- The exact right-ordered expansion at one center i for a fixed output j.
 `u = A_i^*`, `x = W_ji`, `q = Q_j`, `p = P_Xi`. The finite sum over k
 is expanded as separate bad-site and residual pieces. -/
theorem center (S : Finset ι) (F r d : ι → A) (x u z ri di rj dj p : A)
    (hp : 1-p = ∑ k ∈ S, F k * (r k + d k)) :
    x*(ri+di) - u*(rj+dj) - x*z*p =
    (x*(di-z) - u*dj + x*z*(∑ k ∈ S, F k*d k)) +
    (x*ri - u*rj + x*z*(∑ k ∈ S, F k*r k)) := by
  have h : 1-p = (∑ k ∈ S, F k*r k) + (∑ k ∈ S, F k*d k) := by
    rw [hp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => mul_add _ _ _)
  have h' : p = 1 - ((∑ k ∈ S, F k*r k) + (∑ k ∈ S, F k*d k)) := by
    rw [← h, sub_sub_cancel]
  rw [h']; noncomm_ring

/-- Cancellation leaving (S12), given the exact conjugation with remainder.
No inverse of a constraint is used. U and V are the forward and inverse step. -/
theorem step (q U V B E Y : A) (hq : q*q=q) (h : U*V=1) (h' : V*U=1)
    (hexact : V*q*U = E + B + Y) :
    (q - q*(U*E*V + U*Y*V))*U = q*U*B := by
  have e : q*U*(E+B+Y) = q*U := by
    rw [← hexact, ← mul_assoc, ← mul_assoc, mul_assoc q U V, h, mul_one, hq]
  have f : (q-q*(U*E*V+U*Y*V))*U = q*U-q*U*E-q*U*Y := by
    rw [sub_mul, mul_assoc q, add_mul, mul_assoc (U*E), mul_assoc (U*Y), h', mul_one, mul_one]
    noncomm_ring
  rw [f, ← sub_add_eq_sub_sub, sub_eq_iff_eq_add]
  calc
    _ = q*U*(E+B+Y) := e.symm
    _ = _ := by noncomm_ring

/-- Numerical scale inequality at the first radius to which the tail induction applies. -/
theorem radius_slack (s : ℝ) (hs : 2048 ≤ s) :
    Real.sqrt s / 2 ≤ min (6*Real.sqrt s) (s/64) - 18*Real.sqrt (s/16384) := by
  have hs0 : 0 ≤ s := by linarith
  have h128 : Real.sqrt 16384 = 128 := by
    rw [show (16384 : ℝ) = 128^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_div hs0, h128]
  have hroot : 42 ≤ Real.sqrt s :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt hs0]; linarith) (Real.sqrt_nonneg _)
  have hlin : 42 * Real.sqrt s ≤ s := by
    have h := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg s)
    rwa [← pow_two, Real.sq_sqrt hs0] at h
  rw [le_sub_iff_add_le]
  exact le_min (by linarith) (by linarith)

#print axioms metric_contract
#print axioms center
#print axioms step
#print axioms radius_slack
end Transport
