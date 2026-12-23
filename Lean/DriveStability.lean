module

public import DriveTiles

public section
namespace RTwo
namespace Drive
open NormedSpace Set
variable {A : Type*} [NormedRing A] {a b c r s x y p q : ℝ} {X Y U V : A}

theorem glue_dist (y1 : ‖Y‖ ≤ 1) (u1 : ‖U‖ ≤ 1)
    (l : dist (X,x) (U,p) ≤ r*(c-a)) (h : dist (Y,y) (V,q) ≤ r*(b-c)) :
    dist (Y*X,x+y) (V*U,p+q) ≤ r*(b-a) := by
  simp only [Prod.dist_eq,max_le_iff] at l h ⊢; simp only [dist_eq_norm] at l h ⊢
  constructor
  · exact (telescope y1 u1 h.1 l.1).trans_eq (by ring)
  · rw [show x+y-(p+q) = (x-p)+(y-q) by ring]
    exact (norm_add_le _ _).trans ((add_le_add l.2 h.2).trans_eq (by ring))

variable [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [CStarRing A] [StarModule ℝ A] [Nontrivial A]
  {G : ℝ → A} {v : ℝ → ℝ}

theorem label_dist (ab : a ≤ b) (sx : star X = -X) (sy : star Y = -Y)
    (h : ∀ t ∈ Ioo a b, ‖X-G t‖ ≤ r ∧ |x-v t| ≤ r)
    (k : ∀ t ∈ Ioo a b, ‖Y-G t‖ ≤ s ∧ |y-v t| ≤ s) :
    dist (exp ((b-a) • X),(b-a)*x) (exp ((b-a) • Y),(b-a)*y) ≤ (r+s)*(b-a) := by
  rcases ab.eq_or_lt with e|e
  · subst b; simp
  obtain ⟨u,eu,ue⟩ := exists_between e
  have m := h u ⟨eu,ue⟩; have n := k u ⟨eu,ue⟩
  simp only [Prod.dist_eq,max_le_iff]; simp only [dist_eq_norm]
  constructor
  · apply exp_dist sx sy (sub_nonneg.mpr ab)
    exact (sub_sub_sub_cancel_right X Y (G u)) ▸ norm_sub_le_of_le m.1 n.1
  · have z := norm_sub_le_of_le (show ‖x-v u‖ ≤ r from m.2) (show ‖y-v u‖ ≤ s from n.2)
    rw [sub_sub_sub_cancel_right] at z
    rw [← mul_sub,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr ab),mul_comm]
    exact mul_le_mul_of_nonneg_right z (sub_nonneg.mpr ab)

namespace Tiles

theorem vs_label (u : Tiles G v r a b X x) (sy : star Y = -Y)
    (k : ∀ t ∈ Ioo a b, ‖Y-G t‖ ≤ s ∧ |y-v t| ≤ s) :
    dist (X,x) (exp ((b-a) • Y),(b-a)*y) ≤ (r+s)*(b-a) := by
  induction u with
  | slab ab sk near => exact label_dist ab sk sy near k
  | @join a c b U V p q l h il ih =>
    rw [join_exp Y a c b,show (b-a)*y = (c-a)*y+(b-c)*y by ring]
    exact glue_dist h.norm.le (flow_norm sy _).le
      (il (fun t z => k t ⟨z.1,z.2.trans_le h.ordered⟩)) (ih (fun t z => k t ⟨l.ordered.trans_lt z.1,z.2⟩))

/-- The two step functions need not have related partitions or tags. -/
theorem stable (u : Tiles G v r a b X x) (w : Tiles G v s a b Y y) :
    dist (X,x) (Y,y) ≤ (r+s)*(b-a) := by
  induction w generalizing X x with
  | slab _ sy k => exact u.vs_label sy k
  | join l h il ih =>
    obtain ⟨V,W,p,q,f,g,rfl,rfl⟩ := u.cut l.ordered h.ordered
    exact glue_dist g.norm.le l.norm.le (il f) (ih g)

#print axioms stable
end Tiles
end Drive
end RTwo
