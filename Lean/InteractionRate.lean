module

public import ContactPairs

public section
namespace RTwo
open ROne
variable {J A : Type*} [NormedRing A] {G : Geometry J A} {α β L V : ℝ} {d R : ℕ}

/-- Temporary stronger weight for finitely many preliminary rotations. A loss in
its rate pays for the contact count even on large initial supports. -/
@[expose] noncomputable def rateW (G : Geometry J A) (α : ℝ) (X : Finset J) :=
  Real.exp (α * ((X.card:ℝ) + extent G X))
@[expose] noncomputable def charged (G : Geometry J A) (α : ℝ) (F : Finset J → A) (X : Finset J) :=
  rateW G α X * ‖F X‖

theorem charged_nonneg (G : Geometry J A) (α : ℝ) (F : Finset J → A) (X : Finset J) :
    0 ≤ charged G α F X := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

theorem rate_mono (h : β ≤ α) (X : Finset J) : rateW G β X ≤ rateW G α X := by
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (by positivity))

theorem rate_pay (h : β < α) (X : Finset J) : (X.card:ℝ) * rateW G β X ≤
    (α-β)⁻¹ * rateW G α X := by
  have dx := sub_pos.mpr h
  have e : (α-β)*X.card ≤ Real.exp ((α-β)*(X.card + (extent G X:ℝ))) := by
    have t := Real.add_one_le_exp ((α-β)*(X.card + (extent G X:ℝ)))
    linarith only [t,mul_nonneg dx.le (Nat.cast_nonneg (α:=ℝ) (extent G X))]
  rw [← div_eq_inv_mul, le_div_iff₀ dx, mul_comm _ (α-β),← mul_assoc]
  refine (mul_le_mul_of_nonneg_right e (Real.exp_pos _).le).trans_eq ?_
  unfold rateW; rw [← Real.exp_add]; congr 1; ring

variable [DecidableEq J]
theorem rate_touch (h : 0 ≤ α) {X Y : Finset J} (meet : ¬Disjoint X Y) :
    rateW G α (X ∪ Y) ≤ rateW G α X * rateW G α Y := by
  unfold rateW; rw [← Real.exp_add,Real.exp_le_exp,← mul_add]
  apply mul_le_mul_of_nonneg_left _ h
  have h1 : ((X ∪ Y).card:ℝ) ≤ X.card + (Y.card:ℝ) := by exact_mod_cast Finset.card_union_le X Y
  have h2 : (extent G (X ∪ Y):ℝ) ≤ extent G X + (extent G Y:ℝ) := by
    exact_mod_cast meet_extent (G:=G) meet le_rfl le_rfl
  linarith only [h1,h2]

variable [Fintype J] {F : Finset J → A}
@[expose] def AtRate (G : Geometry J A) (α : ℝ) (F : Finset J → A) (L : ℝ) :=
  PerSite (charged G α F) L

theorem AtRate.weaken (a : AtRate G α F L) {M : ℝ} (h : L ≤ M) : AtRate G α F M :=
  fun i => (a i).trans h

theorem AtRate.lower (a : AtRate G α F L) (h : β ≤ α) : AtRate G β F L := by
  intro i; apply le_trans _ (a i); apply Finset.sum_le_sum; intro X _
  exact mul_le_mul_of_nonneg_right (rate_mono h X) (norm_nonneg _)

theorem AtRate.pay (a : AtRate G α F L) (h : β < α) :
    PerSite (fun X => (X.card:ℝ) * charged G β F X) ((α-β)⁻¹ * L) := by
  intro i; apply le_trans _ (mul_le_mul_of_nonneg_left (a i) (inv_nonneg.mpr (sub_nonneg.mpr h.le)))
  rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro X _
  unfold charged; rw [← mul_assoc,← mul_assoc]; exact mul_le_mul_of_nonneg_right (rate_pay h X) (norm_nonneg _)

theorem AtRate.toContact (a : AtRate G α F L) (h : β < α) (hb : 0 ≤ β) :
    Contact G id F β ((α-β)⁻¹ * L) := by
  intro i; apply le_trans _ (a.pay h i); apply Finset.sum_le_sum; intro X _
  unfold charged rateW; rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hb)

@[expose] noncomputable def finiteFee (V : ℝ) (d R : ℕ) (α : ℝ) :=
  Real.exp (α * (volume V d R + R))

theorem finite_rate (growth : Growth G V d) (ha : 0 ≤ α) (range : Reach G F R) (cost : Price F L) :
    AtRate G α F (finiteFee V d R α * L) := by
  intro i; apply le_trans _ (mul_le_mul_of_nonneg_left (cost i) (Real.exp_pos _).le)
  rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro X hx
  by_cases zero : F X = 0
  · simp [charged,zero]
  have sub : X ⊆ ball G i R := fun j hj => mem_ball.mpr
    ((extent_bound G (Finset.mem_filter.mp hx).2 hj).trans (range X zero))
  have a := (Nat.cast_le.mpr (Finset.card_le_card sub)).trans (growth.2 i R)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add a (Nat.cast_le.mpr (range X zero))) ha)

#print axioms rate_touch
#print axioms AtRate.toContact
#print axioms finite_rate
end RTwo
