module

public import AttachmentPrice

public section
namespace RTwo
open ROne Set NormedSpace
variable {J A : Type*} [NormedRing A] [DecidableEq J] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {F : Finset J → A} {a : J → A} {x : A} {W : Finset J}
  {v L K t s : ℝ} {i : J} {h r : ℕ}

@[expose] noncomputable def coneFee (v t : ℝ) (r : ℕ) := Real.exp (2*v*|t| - r)

theorem cone_nonneg (v t : ℝ) (r : ℕ) : 0 ≤ coneFee v t r := (Real.exp_pos _).le

theorem cone_low (hv : 0 < v) (t : ℝ) (r : ℕ) : Real.exp (-(r:ℝ)) ≤ coneFee v t r := by
  apply Real.exp_le_exp.mpr; linarith only [mul_nonneg hv.le (abs_nonneg t)]

theorem cone_time (hl : 0 ≤ L) (speed : 4*L ≤ v) (st : |s| ≤ |t|) (r : ℕ) :
    L*|s| * Real.exp (v*|s| - r) ≤ coneFee v t r := by
  have h : L ≤ v := by linarith only [speed,hl]
  have m := mul_le_mul_of_nonneg_left st (hl.trans h)
  have a : L*|s| ≤ Real.exp (v*|t|) := by
    linarith only [m,mul_le_mul_of_nonneg_right h (abs_nonneg s),Real.add_one_le_exp (v*|t|)]
  apply (mul_le_mul_of_nonneg_right a (Real.exp_pos _).le).trans
  rw [← Real.exp_add,coneFee,Real.exp_le_exp]; linarith only [m]

omit [DecidableEq J] in
theorem card_le_of_sub (sub : ball G i r ⊆ W) (hw : (W.card:ℝ) ≤ K) : ((ball G i r).card:ℝ) ≤ K :=
  (Nat.cast_le.mpr (Finset.card_le_card sub)).trans hw

variable [NormedAlgebra ℝ A] [StarRing A] [CompleteSpace A] [CStarRing A] [Nontrivial A] [StarModule ℝ A]
  (net : Regions G B) (site : ∀ i, a i ∈ B {i}) (mem : ∀ X, F X ∈ B X)
  (sa : ∀ i, star (a i) = -a i) (sf : ∀ X, star (F X) = -F X)

include net site mem sa sf in
theorem cone_ball (p : Contact G id F 1 L) (hl : 0 ≤ L) (hv : 0 < v) (speed : 4*L ≤ v)
    (u : Exterior B (ball G i h) x) (sub : ball G i (h+r) ⊆ W) (hw : (W.card:ℝ) ≤ K) (st : |s| ≤ |t|) :
    ‖evolve (regionGen a F W) s x - evolve (regionGen a F (ball G i (h+r))) s x‖ ≤
      4*‖x‖*K*coneFee v t r := by
  have a := ball_lr net site mem sa sf (u.sees site mem) (Nat.le_add_right h r) sub p hl hv speed s
  have cnt := card_le_of_sub ((balls_nested (Finset.Subset.refl (ball G i h)) (Nat.le_add_right h r)).trans sub) hw
  rw [norm_sub_rev]; apply a.trans
  rw [Nat.cast_add,show v*|s| + (h:ℝ) - (h+r:ℝ) = v*|s| - r by ring]
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left cnt (by positivity : 0 ≤ 4*‖x‖))
    (cone_time hl speed st r) (by positivity) (mul_nonneg (by positivity) ((Nat.cast_nonneg _).trans cnt)))
  exact le_of_eq (by ring)

include net site mem sa sf in
theorem cone_origin (p : Contact G id F 1 L) (hl : 0 ≤ L) (hv : 0 < v) (speed : 4*L ≤ v)
    (u : Exterior B (ball G i 0) x) (sub : ball G i r ⊆ W) (hw : (W.card:ℝ) ≤ K) (st : |s| ≤ |t|) :
    ‖evolve (regionGen a F W) s x - evolve (regionGen a F (ball G i r)) s x‖ ≤
      4*‖x‖*K*coneFee v t r := by
  simpa only [zero_add] using cone_ball net site mem sa sf p hl hv speed u (r:=r) (by simpa using sub) hw st

#print axioms cone_time
#print axioms cone_ball
#print axioms cone_origin
end RTwo
