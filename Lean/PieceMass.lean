module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PieceTouch

public section
namespace RTwo
namespace Chrono
open ROne Drive Set
variable {B : Type*} [NormedAddCommGroup B] {a b : ℝ} {D : ℝ → B}
  {M L : ℝ → ℝ} {z : ℝ}

/-- Scalar differential inequality, without dividing by a potentially
zero initial cost. The price can vary throughout every piece. -/
theorem growth_bound (h : Pieces D a b) (m : ContinuousOn M (Icc a b)) (l : ContinuousOn L (Icc a b))
    (m₀ : M a = 0) (l₀ : L a = 0) (nz : 0 ≤ z)
    (d : ∀ t ∈ Ioo a b, ContinuousAt D t → ∃ u v,
      HasDerivAt M u t ∧ HasDerivAt L v t ∧ u ≤ 2*v*(z+M t)) :
    M b ≤ z*Real.exp (2*L b) := by
  have w : ContinuousOn (fun t => -(z+M t)*Real.exp (-(2*L t))) (Icc a b) := by fun_prop
  have r := rises h w (by
    intro t ht ct
    obtain ⟨u,v,du,dv,uv⟩ := d t ht ct
    refine ⟨_,(du.const_add z).neg.mul ((Real.hasDerivAt_exp _).comp t (dv.const_mul 2).neg),?_⟩
    change 0 ≤ -u*Real.exp (-(2*L t)) + -(z+M t)*(Real.exp (-(2*L t)) * -(2*v))
    linarith only [mul_le_mul_of_nonneg_right uv (Real.exp_pos (-(2*L t))).le])
  rw [m₀,l₀,mul_zero,neg_zero,Real.exp_zero,add_zero,mul_one,Real.exp_neg,← div_eq_mul_inv] at r
  have q := (le_div_iff₀ (Real.exp_pos _)).mp r
  linarith only [q,nz]

variable {J A : Type*} [Fintype J] [DecidableEq J] [NormedRing A]
  {F : ℝ → Finset J → A} {Z : ℝ → A} {G : Geometry J A} {w : Weight}
  {T : Finset (Finset J)} {S : Finset J} {i : J}

theorem instant_mass {E : Finset J → A} {c p : Finset J → ℝ} {x : A} {v : ℝ}
    (fee : LRprice G w E v) (np : ∀ Y, 0 ≤ p Y)
    (d : ∀ Y, c Y ≤ probeSource E S x Y + 2*‖E Y‖ * touchMass p Y) (i : J) :
    massLR G w i c ≤ 2*v*(‖x‖*lrCharge G w i S+massLR G w i p) := by
  have e : massLR G w i c ≤ massLR G w i (probeSource E S x) +
      massLR G w i (fun Y => 2*‖E Y‖*touchMass p Y) := by
    unfold massLR; rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro Y _
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (d Y) (lr_nonneg _ _ _ _)
  exact (e.trans (add_le_add (source_total fee i S x) (feedback_total fee i np))).trans_eq (by ring)

variable [NormedAlgebra ℝ A] [StarRing A] [CompleteSpace A] [CStarRing A] [StarModule ℝ A] [Nontrivial A]

theorem accumulated (h : Pieces F a b) (sk : ∀ s ∈ Ioo a b, ∀ X, star (F s X) = -F s X)
    (c : ContinuousOn Z (Icc a b))
    (d : ∀ s ∈ Ioo a b, ContinuousAt F s → HasDerivAt Z (bracket (total T (F s)) (Z s)) s)
    (sep : ∀ s ∈ Ioo a b, ∀ r ∈ Ioo a b, ∀ Y X, Disjoint Y X → Commute (F s X) (F r Y))
    (start : ∀ r ∈ Ioo a b, ∀ Y, Disjoint S Y → Commute (Z a) (F r Y))
    {v : (Finset J → A) → ℝ} (cv : Continuous v)
    (fee : ∀ t ∈ Ioo a b, LRprice G w (F t) (v (F t))) (i : J) :
    massLR G w i (paid F Z a b) ≤ ‖Z a‖*lrCharge G w i S*Real.exp (2*(∫ s in a..b, v (F s))) := by
  have pv := map_pieces h cv
  let m := fun t => massLR G w i (paid F Z a t)
  have cm : ContinuousOn m (Icc a b) :=
    continuousOn_finsetSum _ (fun X _ => continuousOn_const.mul (paid_cont h c X))
  apply growth_bound h cm (primitive_cont pv) (by simp [m,paid_zero,massLR]) intervalIntegral.integral_same
    (mul_nonneg (norm_nonneg _) (lr_nonneg _ _ _ _))
  intro t ht ct
  have dm : HasDerivAt m (massLR G w i (spend F Z t)) t :=
    HasDerivAt.fun_sum (A:=fun X s => lrCharge G w i X*paid F Z a s X)
      (A':=fun X => lrCharge G w i X*spend F Z t X)
      (fun X _ => (paid_deriv h c ht ct X).const_mul _)
  exact ⟨_,_,dm,primitive_deriv pv ht (cv.continuousAt.comp ct),
    instant_mass (fee t ht) (paid_pos F Z ht.1.le) (instant h sk c d sep start ht) i⟩

#print axioms growth_bound
#print axioms instant_mass
#print axioms accumulated
end Chrono
end RTwo
