module

public import UniformScales

public section
namespace ROne
variable {I A H : Type*} [Fintype I]

/-- Scalar Schur test. Both marginal bounds have to be supplied for the
same kernel. The conclusion does not pay the number of indices. -/
theorem scalar_schur (f : I → I → ℝ) (x y : I → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (pos : ∀ i j, 0 ≤ f i j) (row : ∀ i, ∑ j, f i j ≤ a) (col : ∀ j, ∑ i, f i j ≤ a)
    (hy : ∀ i, 0 ≤ y i) (h : ∀ i, y i ≤ ∑ j, f i j * x j) :
    ∑ i, (y i)^2 ≤ a^2 * ∑ j, (x j)^2 := by
  have per (i : I) : (y i)^2 ≤ a * ∑ j, f i j * (x j)^2 := by
    have s := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j => Real.sqrt (f i j)) (fun j => Real.sqrt (f i j)*x j)
    simp only [← mul_assoc, ← pow_two, mul_pow, Real.sq_sqrt (pos i _)] at s
    apply ((sq_le_sq₀ (hy i) ((hy i).trans (h i))).mpr (h i)).trans
    apply s.trans
    exact mul_le_mul_of_nonneg_right (row i) (Finset.sum_nonneg
      (fun j _ => mul_nonneg (pos i j) (sq_nonneg _)))
  apply (Finset.sum_le_sum (fun i _ => per i)).trans
  rw [← Finset.mul_sum, Finset.sum_comm, pow_two, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (col j) (sq_nonneg _)

variable [DecidableEq I] [NormedRing A] [NormedAddCommGroup H]
    {G : Geometry I A} {w : Weight} {T M : Matrix I I A} {q : ℝ}

/-- Weight loss is charged only on the correction, never on the identity.
For a vector v, the intended additive map ev is evaluation X ↦ Xv. -/
theorem InverseData.weighted_schur (h : InverseData G w M T q)
    (ev : A →+ H) (eval : ∀ X Y, ‖ev (X*Y)‖ ≤ ‖X‖*‖ev Y‖)
    (ν : I → ℝ) {g top : ℝ} (hg : 0 < g) (ht : 0 ≤ top)
    (lower : ∀ i, g ≤ ν i) (upper : ∀ i, ν i ≤ top) (x : I → A) :
    ∑ i, ν i * ‖ev ((1+T).mulVec x i)‖^2 ≤
      (1 + Real.sqrt (top/g)*(2*q))^2 * ∑ j, ν j * ‖ev (x j)‖^2 := by
  let κ := Real.sqrt (top/g)
  have kp : 0 ≤ κ := Real.sqrt_nonneg _
  have hp (i : I) := hg.le.trans (lower i)
  have ratio (i j : I) : Real.sqrt (ν i) ≤ κ * Real.sqrt (ν j) := by
    apply (Real.sqrt_le_sqrt (upper i)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (lower j)) kp)
    unfold κ
    rw [Real.sqrt_div ht, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hg).ne']
  let f (i j : I) := (if i = j then (1:ℝ) else 0) + κ * ‖T i j‖
  let r (i : I) := Real.sqrt (ν i) * ‖ev (x i)‖
  let s (i : I) := Real.sqrt (ν i) * ‖ev ((1+T).mulVec x i)‖
  have fr (i : I) : ∑ j, f i j ≤ 1 + κ*(2*q) := by
    unfold f
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simpa using add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left (h.schur.row i) kp)
  have fc (j : I) : ∑ i, f i j ≤ 1 + κ*(2*q) := by
    unfold f
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simpa using add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left (h.schur.col j) kp)
  have e (i : I) : s i ≤ ∑ j, f i j * r j := by
    have act : (1+T).mulVec x i = x i + ∑ j, T i j * x j := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec]; rfl
    unfold s f
    rw [act, map_add, map_sum]
    simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    apply le_trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add le_rfl (norm_sum_le _ _))) (Real.sqrt_nonneg _))
    rw [mul_add, Finset.mul_sum]
    apply add_le_add le_rfl
    apply Finset.sum_le_sum; intro j _
    apply le_trans (mul_le_mul (ratio i j) (eval (T i j) (x j)) (norm_nonneg _)
      (mul_nonneg kp (Real.sqrt_nonneg _)))
    unfold r; exact le_of_eq (by ring)
  have app := scalar_schur f r s (show 0 ≤ 1+κ*(2*q) by have := h.schur.pos; positivity)
    (fun i j => by unfold f; split <;> positivity) fr fc (fun _ => by unfold s; positivity) e
  simpa only [r,s,κ,mul_pow,Real.sq_sqrt (hp _)] using app

/-- Explicit coefficient on l at the fixed second width. -/
@[expose] noncomputable def Uniform.schurCost (u : Uniform) (top : ℝ) :=
  let κ := Real.sqrt (top/u.g)
  (2*κ+κ^2) * (2*u.price 1 u.η u.t)

theorem wide_linear (u : Uniform) {l : ℝ} (hl : 0 < l) (hb : l < u.threshold)
    (h : InverseData G w M T (u.price l u.η u.t))
    (ev : A →+ H) (eval : ∀ X Y, ‖ev (X*Y)‖ ≤ ‖X‖*‖ev Y‖)
    (ν : I → ℝ) {top : ℝ} (ht : 0 ≤ top)
    (lower : ∀ i, u.g ≤ ν i) (upper : ∀ i, ν i ≤ top) (x : I → A) :
    ∑ i, ν i * ‖ev ((1+T).mulVec x i)‖^2 ≤
      (1 + u.schurCost top * l) * ∑ j, ν j * ‖ev (x j)‖^2 := by
  have hg : 0 < u.g := by linarith only [u.heta,u.gap]
  apply (h.weighted_schur ev eval ν hg ht lower upper x).trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun j _ =>
    mul_nonneg (hg.le.trans (lower j)) (sq_nonneg _)))
  let b := 2*u.price l u.η u.t
  have b1 : b ≤ 1 := by unfold b; linarith only [u.small_price hl (u.narrower hb).le u.need₂]
  have hb0 : 0 ≤ b := h.schur.pos
  have lin : 2*u.price 1 u.η u.t*l = b := by unfold b Uniform.price Uniform.refCost; ring
  let κ := Real.sqrt (top/u.g)
  change (1+κ*b)^2 ≤ 1 + ((2*κ+κ^2)*(2*u.price 1 u.η u.t))*l
  rw [mul_assoc, lin]
  linarith only [mul_le_mul_of_nonneg_left (show b^2 ≤ b by
    rw [pow_two]; exact mul_le_of_le_one_left hb0 b1) (sq_nonneg κ)]

#print axioms wide_linear
#print axioms scalar_schur
#print axioms InverseData.weighted_schur
end ROne
