module

public import InteractionRate

public section
namespace RTwo
open ROne
variable {J A : Type*} [NormedRing A] [DecidableEq J] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {F D : Finset J → A} {α β L M : ℝ}

/-- Take the norm after regrouping, then assign each pair to its actual union.
This is valid without a bound on the number of ways of forming that union. -/
theorem ungroup_norm (G : Geometry J A) (β : ℝ) (F D : Finset J → A) (i : J) :
    (∑ Z with i ∈ Z, charged G β (joinAd F D) Z) ≤
    ∑ X, ∑ Y, if i ∈ X ∪ Y then rateW G β (X ∪ Y) * ‖bracket (F X) (D Y)‖ else 0 := by
  have elem (Z : Finset J) : charged G β (joinAd F D) Z ≤
      ∑ X, ∑ Y, if X ∪ Y = Z then rateW G β (X ∪ Y) * ‖bracket (F X) (D Y)‖ else 0 := by
    unfold charged joinAd
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro X _
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro Y _
    split
    · next h => rw [h]; exact le_rfl
    · simp
  apply (Finset.sum_le_sum (fun Z _ => elem Z)).trans
  rw [Finset.sum_comm]; apply Finset.sum_le_sum; intro X _
  rw [Finset.sum_comm]; apply Finset.sum_le_sum; intro Y _
  simp

omit [Fintype J] in
theorem pair_rate (h : 0 ≤ β) {X Y : Finset J} (meet : ¬Disjoint X Y) :
    rateW G β (X ∪ Y) * ‖bracket (F X) (D Y)‖ ≤ 2*charged G β F X*charged G β D Y := by
  apply (mul_le_mul (rate_touch h meet) (bracket_cost _ _) (norm_nonneg _)
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans_eq
  unfold charged; ring

variable [StarRing A] [NormedAlgebra ℝ A] (net : Regions G B) (f : Supported B F) (d : Supported B D)

include net f d in
theorem join_price (hb : 0 ≤ β) (gap : β < α) (a : AtRate G α F L) (b : AtRate G α D M) :
    AtRate G β (joinAd F D) (4 * (α-β)⁻¹ * L * M) := by
  intro i
  let x := charged G β F
  let y := charged G β D
  have px := charged_nonneg G β F
  have py := charged_nonneg G β D
  have first := pair_bound px py (a.pay gap) (b.lower gap.le) i
  have second := pair_bound py px (b.pay gap) (a.lower gap.le) i
  refine (ungroup_norm G β F D i).trans ?_
  calc
    _ ≤ ∑ X, ∑ Y, (feePair x y i X Y + feePair y x i Y X) := by
      apply Finset.sum_le_sum; intro X _; apply Finset.sum_le_sum; intro Y _
      refine both_anchors px py i X Y _ ?_ (pair_rate hb)
      intro sep
      have z : bracket (F X) (D Y) = 0 := sub_eq_zero.mpr (net.separated (f.2 X) (d.2 Y) sep).eq
      simp [z]
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f:=fun X Y => feePair y x i Y X)]
      exact (add_le_add first second).trans_eq (by ring)

#print axioms ungroup_norm
#print axioms join_price
end RTwo
