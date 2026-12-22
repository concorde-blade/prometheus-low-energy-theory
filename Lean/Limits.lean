module

public import Mathlib.Topology.Algebra.Star
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

/- (S17): the remaining numerical series and fixed-volume limit after
obtaining the estimates on each scale. No assertion of norm convergence
uniform in volume is used. The local tail induction itself is not assumed
as a theorem of Lean; it remains an external input when applying the result. -/
open Filter Topology
namespace Scales

/-- With R_n = R_0 M^n the weight exp(c R_n^ξ) is of the form
exp(c' r^n), r = M^ξ. The factor exp(a n) pays any fixed power of R_n. -/
theorem weighted_series (a c b r q : ℝ) (hb : 0 < b) (hr : 0 ≤ r)
    (hrq : r < q) (hq : 1 < q) :
    Summable (fun n : ℕ => Real.exp (a * n + c*r^n - b*q^n)) := by
  have hq0 : 0 < q := by linarith
  have t1 : Tendsto (fun n : ℕ => (n:ℝ) / q^n) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hq
  have t2 := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr hq0.le)
    ((div_lt_one hq0).mpr hrq)
  have t3 : Tendsto (fun n : ℕ => (a+1) * (n / q^n) + c*(r/q)^n) atTop (𝓝 0) := by
    simpa using (t1.const_mul (a+1)).add (t2.const_mul c)
  have sm := summable_geometric_of_lt_one (Real.exp_pos (-1)).le
    (Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0))
  apply Summable.of_norm_bounded_eventually sm
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [t3.eventually_lt_const hb] with n hn
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, ← add_div] at hn
  have h := (div_lt_iff₀ (pow_pos hq0 n)).mp hn
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul, Real.exp_le_exp]
  linarith only [h]

variable {A : Type*} [NormedRing A]
/-- Propagate a per-step cost through multiplication by contractions.
The increments can have a volume-dependent summable majorant. -/
theorem increments (U J : ℕ → A) (d : ℕ → ℝ) (hU : ∀ n, ‖U n‖ ≤ 1)
    (hJ : ∀ n, ‖J n - 1‖ ≤ d n) (hs : ∀ n, U (n+1) = J n * U n) :
    ∀ n, dist (U n) (U n.succ) ≤ d n := by
  intro n
  rw [dist_comm, dist_eq_norm, hs, show J n * U n - U n = (J n-1)*U n by rw [sub_mul, one_mul]]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hU n)).trans (hJ n))

/-- Use separate majorants for the two directions. In a Hilbert-space
realization choose V_n=U_n^*. The algebraic conclusion is invertibility. -/
theorem fixed_volume [CompleteSpace A] (U V : ℕ → A) (d e : ℕ → ℝ)
    (hU : ∀ n, dist (U n) (U n.succ) ≤ d n)
    (hV : ∀ n, dist (V n) (V n.succ) ≤ e n)
    (hd : Summable d) (he : Summable e)
    (hUV : ∀ n, U n * V n = 1) (hVU : ∀ n, V n * U n = 1) :
    ∃ u v : A, Tendsto U atTop (𝓝 u) ∧ Tendsto V atTop (𝓝 v) ∧ u*v=1 ∧ v*u=1 := by
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable d hU hd)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable e hV he)
  refine ⟨u, v, hu, hv, ?_, ?_⟩
  · exact tendsto_nhds_unique (hu.mul hv)
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (hUV n).symm)))
  · exact tendsto_nhds_unique (hv.mul hu)
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (hVU n).symm)))

/-- A right zero is exact at the limit, not merely small. B can depend on
volume. No sum over sectors or uniform limit in graph size is taken. -/
theorem right_zero (U : ℕ → A) (Q P u : A) (hu : Tendsto U atTop (𝓝 u))
    (d : ℕ → ℝ) (hd : Summable d) (B : ℝ)
    (h : ∀ n, ‖Q * U n * P‖ ≤ B*d n) : Q*u*P = 0 := by
  have t : Tendsto (fun n => ‖Q * U n * P‖) atTop (𝓝 ‖Q*u*P‖) :=
    ((hu.const_mul Q).mul_const P).norm
  have l := le_of_tendsto_of_tendsto t (hd.tendsto_atTop_zero.const_mul B)
    (Eventually.of_forall h)
  rw [mul_zero] at l
  exact norm_eq_zero.mp (le_antisymm l (norm_nonneg _))

/-- A block column can be implemented in a corner of the same operator ring,
using the metric square roots in the rows. X is an arbitrary test factor.
The bound is on the product, not a sum of column norms at every scale. -/
theorem finite_transport (r U B : ℕ → A) (e : ℕ → ℝ) (U0 : U 0 = 1)
    (hB : ∀ n, ‖B n‖ ≤ 1 + e n)
    (hs : ∀ n, r (n+1) * U (n+1) = B n * (r n * U n)) (X : A) (n : ℕ) :
    ‖r n * U n * X‖ ≤ Real.exp (∑ j ∈ Finset.range n, e j) * ‖r 0 * X‖ := by
  induction n with
  | zero => simp [U0]
  | succ n ih =>
    rw [hs, mul_assoc (B n), Finset.sum_range_succ, add_comm, Real.exp_add, mul_assoc (Real.exp (e n))]
    have h : ‖B n‖ ≤ Real.exp (e n) :=
      (hB n).trans (by rw [add_comm]; exact Real.add_one_le_exp _)
    exact (norm_mul_le _ _).trans (mul_le_mul h ih (norm_nonneg _) (Real.exp_pos _).le)

/-- Given the single-step estimates and convergence of the rows, produce ONE
unitary for ALL testing factors, together with the exact zero. d can depend
on system size; only the summable bound on e enters the final comparison. -/
theorem common_unitary [CompleteSpace A] [StarRing A] [ContinuousStar A]
    (r U B : ℕ → A) (Q : A) (d e : ℕ → ℝ)
    (U0 : U 0 = 1) (hU : ∀ n, star (U n) * U n = 1) (hU' : ∀ n, U n * star (U n) = 1)
    (hstep : ∀ n, dist (U n) (U n.succ) ≤ d n) (hd : Summable d)
    (he : ∀ n, 0 ≤ e n) (hes : Summable e) (hB : ∀ n, ‖B n‖ ≤ 1 + e n)
    (hs : ∀ n, r (n+1) * U (n+1) = B n * (r n * U n))
    (hr : Tendsto r atTop (𝓝 Q)) :
    ∃ W, Tendsto U atTop (𝓝 W) ∧ star W * W = 1 ∧ W * star W = 1 ∧
       (∀ X, ‖Q * W * X‖ ≤ Real.exp (∑' j, e j) * ‖r 0 * X‖) ∧
       (∀ X, r 0 * X = 0 → Q * W * X = 0) := by
  obtain ⟨W, hw⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable d hstep hd)
  have compare (X : A) : ‖Q * W * X‖ ≤ Real.exp (∑' j, e j) * ‖r 0 * X‖ := by
    apply le_of_tendsto (((hr.mul hw).mul_const X).norm)
    apply Eventually.of_forall
    intro n
    have h := hes.sum_le_tsum (Finset.range n) (fun j _ => he j)
    exact (finite_transport r U B e U0 hB hs X n).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (norm_nonneg _))
  refine ⟨W, hw, ?_, ?_, compare, ?_⟩
  · exact tendsto_nhds_unique (hw.star.mul hw)
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (hU n).symm)))
  · exact tendsto_nhds_unique (hw.mul hw.star)
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (hU' n).symm)))
  · intro X hx
    have q := compare X
    rw [hx, norm_zero, mul_zero] at q
    exact norm_le_zero_iff.mp q

#print axioms common_unitary

#print axioms weighted_series
#print axioms increments
#print axioms fixed_volume
#print axioms right_zero
end Scales
