module

public import RegionBoundary

public section
namespace RTwo
open ROne Set NormedSpace
variable {J A : Type*} [NormedRing A] [DecidableEq J] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {F : Finset J → A} {a : J → A} {x : A} {S W V : Finset J}
  {w : Weight} {L v : ℝ} {i : J} {r h : ℕ}

omit [Fintype J] [DecidableEq J] in
theorem Sees.reverse (u : Sees a F S x) : Sees (-a) (-F) S x :=
  ⟨fun j hj => (u.1 j hj).neg_right,fun X hX => (u.2 X hX).neg_right⟩

theorem LRprice.reverse (p : LRprice G w F L) : LRprice G w (-F) L := by
  intro i; simpa only [Pi.neg_apply,norm_neg] using p i

theorem region_neg (a : J → A) (F : Finset J → A) (W : Finset J) :
    regionGen (-a) (-F) W = -regionGen a F W := by
  simp only [regionGen,Pi.neg_apply,Finset.sum_neg_distrib,neg_add]

omit [DecidableEq J] in
theorem balls_nested (h : S ⊆ ball G i r) {r' : ℕ} (hr : r ≤ r') : S ⊆ ball G i r' :=
  fun _ hX => mem_ball.mpr ((mem_ball.mp (h hX)).trans hr)

variable [NormedAlgebra ℝ A] [StarRing A] [CompleteSpace A] [CStarRing A] [Nontrivial A] [StarModule ℝ A]
  (net : Regions G B) (site : ∀ i, a i ∈ B {i}) (mem : ∀ X, F X ∈ B X)
  (sa : ∀ i, star (a i) = -a i) (sf : ∀ X, star (F X) = -F X)

omit [DecidableEq J] [Fintype J] [Nontrivial A] [StarModule ℝ A] [CStarRing A] [StarRing A] [CompleteSpace A] in
theorem evolution_reverse (y : A) (t : ℝ) (x : A) : evolve (-y) (-t) x = evolve y t x := by
  simp only [evolve,neg_neg,neg_smul,smul_neg]

include net site mem sa sf in
theorem all_time_lr (u : Sees a F S x) (start : S ⊆ W) (h : ball G i r ⊆ W) (sub : W ⊆ V)
    (p : LRprice G w F L) (hv : 0 < v) (speed : 4*L ≤ v) (t : ℝ) :
    ‖evolve (regionGen a F W) t x - evolve (regionGen a F V) t x‖ ≤
      4*‖x‖*(lrCharge G w i S*L)/w.val r * Real.exp (v*|t|) * |t| := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]; exact nested_lr net site mem sa sf u start h sub p hv speed ht
  have h' := nested_lr net (a:=-a) (F:=-F) (fun j => (B _).neg_mem (site j)) (fun X => (B _).neg_mem (mem X))
    (fun j => by rw [Pi.neg_apply,star_neg,sa]) (fun X => by rw [Pi.neg_apply,star_neg,sf])
    u.reverse start h sub p.reverse hv speed (neg_nonneg.mpr ht)
  rw [abs_of_nonpos ht]; simpa only [region_neg,evolution_reverse] using h'

omit [CompleteSpace A] [StarRing A] [NormedAlgebra ℝ A] [Nontrivial A] [StarModule ℝ A] [CStarRing A] [DecidableEq J] in
theorem charge_ball (w : Weight) (i : J) (h : ℕ) :
    lrCharge G w i (ball G i h) ≤ ((ball G i h).card:ℝ) * w.val h := by
  exact mul_le_mul_of_nonneg_left (w.mono (Finset.sup_le (fun _ hy => mem_ball.mp hy))) (by positivity)

include net site mem sa sf in
theorem ball_lr (u : Sees a F (ball G i h) x) (inside : h ≤ r) (hw : ball G i r ⊆ V)
    (p : Contact G id F 1 L) (hl : 0 ≤ L) (hv : 0 < v) (speed : 4*L ≤ v) (t : ℝ) :
    ‖evolve (regionGen a F (ball G i r)) t x - evolve (regionGen a F V) t x‖ ≤
      4*‖x‖*((ball G i h).card:ℝ)*L*|t| * Real.exp (v*|t| + h - r) := by
  let w := expWeight 1 zero_le_one
  have p' : LRprice G w F L := p
  have bd := all_time_lr net site mem sa sf u (balls_nested (Finset.Subset.refl _) inside)
    (Finset.Subset.refl (ball G i r)) hw p' hv speed t
  apply bd.trans
  have b := mul_le_mul_of_nonneg_right (charge_ball (G:=G) w i h) hl
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left b (show 0 ≤ 4*‖x‖ by positivity)) (w.pos r).le)
    (Real.exp_pos (v*|t|)).le) (abs_nonneg t))
  simp only [w,expWeight,one_mul,Real.exp_sub,Real.exp_add,div_eq_mul_inv]
  exact le_of_eq (by ring)

#print axioms all_time_lr
#print axioms ball_lr
end RTwo
