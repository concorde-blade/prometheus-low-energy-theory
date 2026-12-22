module

public import TailSum

public section
namespace ROne
open Filter Topology
variable {J A : Type*} [NormedRing A]

/-- The input is a sequence of individual rotations, not its limit. -/
@[expose] def rotations (D : ℕ → A) : ℕ → A
  | 0 => 1
  | n+1 => D n * rotations D n

@[expose] def test (x : J → A) (X : A) : J → A := fun j => x j * X

/-- Noncommutative product in any chosen ordering. -/
theorem product_kernel (Q : J → A) (X : A) (hz : ∀ j, Q j * X = 0) (js : List J) :
    (1 - (js.map (fun j => 1-Q j)).prod) * X = 0 := by
  rw [one_sub_mul, sub_eq_zero]
  induction js with
  | nil => simp
  | cons j js ih => rw [List.map_cons, List.prod_cons, mul_assoc, ← ih, one_sub_mul, hz, sub_zero]

variable [Fintype J] {C rate : ℝ} {a : ℕ} {z : Schedule C a rate}

theorem test_mulVec (M : Matrix J J A) (x : J → A) (X : A) :
    test (M.mulVec x) X = M.mulVec (test x X) := by
  funext j
  change (∑ i, M j i * x i) * X = ∑ i, M j i * (x i * X)
  simp only [Finset.sum_mul, mul_assoc]

/-- Local inputs still needed from S12--15. F is a continuous nonnegative
column functional, e.g. a weighted squared Hilbert-space column norm in a
rank-one test realization. The model must supply its one-step bound, not a
bound on any product. The jump prefactor may depend on the finite volume. -/
structure Steps [StarRing A] (z : Schedule C a rate) (Q : J → A) (F : (J → A) → ℝ) where
  ε : ℕ → ℝ
  T : ℕ → ℝ → ℝ
  recurrence : Schedule.OneStep z ε T
  D : ℕ → A
  r : ℕ → J → A
  M : ℕ → Matrix J J A
  N : ℝ
  unit : ∀ n, star (D n) * D n = 1 ∧ D n * star (D n) = 1
  contraction : ∀ n, ‖D n‖ ≤ 1
  jump : ∀ n, ‖D n - 1‖ ≤ N * ε n
  residual : ∀ n j, ‖r n j - Q j‖ ≤ ε n
  identity : ∀ n, test (r (n+1)) (D n) = (M n).mulVec (r n)
  stepCost : ∀ n, z.charge ε n * Real.exp (z.u n/4) ≤ 1 →
    ∀ x, F ((M n).mulVec x) ≤ (1+z.charge ε n)*F x

namespace Steps
variable [StarRing A] {Q : J → A} {F : (J → A) → ℝ} (b : Steps z Q F)

@[expose] def image (X : A) (n : ℕ) := test (b.r n) (rotations b.D n * X)

theorem advance (X : A) (n : ℕ) : b.image X (n+1) = (b.M n).mulVec (b.image X n) := by
  unfold image
  rw [rotations, mul_assoc, ← test_mulVec, ← b.identity]
  funext j; exact (mul_assoc (b.r (n+1) j) (b.D n) _).symm

theorem annihilate (X : A) (hz : ∀ j, b.r 0 j * X = 0) (n : ℕ) : b.image X n = 0 := by
  induction n with
  | zero => funext j; simpa [image, rotations, test] using hz j
  | succ n ih => rw [b.advance, ih, Matrix.mulVec_zero]

theorem unitary (n : ℕ) : star (rotations b.D n)*rotations b.D n = 1 ∧
    rotations b.D n * star (rotations b.D n) = 1 := by
  induction n with
  | zero => simp [rotations]
  | succ n ih =>
    rw [rotations, star_mul]
    constructor
    · rw [← mul_assoc, mul_assoc _ (star (b.D n)), (b.unit n).1, mul_one, ih.1]
    · rw [← mul_assoc, mul_assoc (b.D n), ih.2, mul_one, (b.unit n).2]

theorem compare_fin (hF : ∀ x, 0 ≤ F x) {δ : ℝ}
    (all : ∀ n, Schedule.Valid z δ b.ε b.T n) (h1 : δ ≤ 1) (X : A) (n : ℕ) :
    F (b.image X n) ≤ Real.exp (∑ j ∈ Finset.range n, z.charge b.ε j) * F (test (b.r 0) X) := by
  induction n with
  | zero => simp [image, rotations]
  | succ n ih =>
    rw [b.advance, Finset.sum_range_succ, add_comm, Real.exp_add, mul_assoc]
    apply (b.stepCost n ((all n).ready h1) _).trans
    exact mul_le_mul (by rw [add_comm]; exact Real.add_one_le_exp _) ih (hF _) (Real.exp_pos _).le

/-- From the moving-tail recurrence and finite-step inputs to one W for all
X. Only convergence at *fixed* volume uses N. The comparison factor, in
contrast, does not contain N. No limit, summability or right-zero propagation
is supplied as a hypothesis. -/
theorem common [NormOneClass A] [CompleteSpace A] [ContinuousStar A]
    (hF : ∀ x, 0 ≤ F x) (hc : Continuous F) {K : ℝ} (hk : 0 ≤ K)
    (hδ : K*Real.exp z.b ≤ 1) (hs : b.ε 0 ≤ K)
    (ht : ∀ s : ℝ, 1/8 ≤ s → b.T 0 s ≤ K * Real.exp (-(rate * Real.sqrt (z.R*s)))) :
    ∃ W, Tendsto (rotations b.D) atTop (𝓝 W) ∧ star W * W = 1 ∧ W * star W = 1 ∧
      (∀ X, F (test Q (W*X)) ≤ (1 + (z.total * Real.exp z.total)*(K*Real.exp z.b)) *
        F (test (b.r 0) X)) ∧
      (∀ X, (∀ j, b.r 0 j * X = 0) → ∀ js : List J,
        (1 - (js.map (fun j => 1-Q j)).prod) * (W*X) = 0) := by
  have all := Schedule.all_scales b.recurrence hk hδ hs ht
  obtain ⟨he, hp, htotal⟩ := Schedule.costs b.recurrence all
  have hn (n : ℕ) : ‖rotations b.D n‖ ≤ 1 := by
    induction n with
    | zero => simp [rotations]
    | succ n ih =>
      rw [rotations]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ih).trans (b.contraction n))
  have jump := Scales.increments (rotations b.D) b.D (fun n => b.N*b.ε n) hn b.jump
    (fun n => by rw [rotations])
  obtain ⟨W,hw⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable _ jump (he.mul_left b.N))
  have lim (X : A) : Tendsto (b.image X) atTop (𝓝 (test Q (W*X))) := by
    apply tendsto_pi_nhds.mpr; intro j
    have hj : Tendsto (fun n => b.r n j) atTop (𝓝 (Q j)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) (fun n => b.residual n j) he.tendsto_atTop_zero)
    exact hj.mul (hw.mul_const X)
  refine ⟨W,hw,?_,?_,?_,?_⟩
  · exact tendsto_nhds_unique (hw.star.mul hw)
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (b.unitary n).1.symm)))
  · exact tendsto_nhds_unique (hw.mul hw.star)
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (b.unitary n).2.symm)))
  · intro X
    apply le_of_tendsto ((hc.tendsto _).comp (lim X))
    apply Eventually.of_forall; intro n
    apply (b.compare_fin hF all hδ X n).trans
    apply mul_le_mul_of_nonneg_right _ (hF _)
    apply Schedule.exp_linear z.total_nonneg (by positivity) hδ
    exact (hp.sum_le_tsum (Finset.range n) (fun j _ => mul_nonneg
      (mul_nonneg z.hc (pow_nonneg (z.radius_pos j).le a)) (b.recurrence.pos j))).trans htotal
  · intro X hz js
    have e : test Q (W*X) = 0 := tendsto_nhds_unique (lim X)
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (b.annihilate X hz n).symm)))
    exact product_kernel Q (W*X) (fun j => congrFun e j) js

#print axioms common
end Steps
end ROne
