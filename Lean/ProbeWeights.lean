module

public import ProbeRegions

public section
namespace RTwo
open ROne
variable {J A : Type*} [NormedRing A] [DecidableEq J] [Fintype J] {G : Geometry J A}
  {F : Finset J → A} {L v : ℝ} {X Y : Finset J} {w : Weight} {b : Finset J → ℝ}

@[expose] noncomputable def expWeight (μ : ℝ) (hm : 0 ≤ μ) : Weight where
  val n := Real.exp (μ*n)
  at0 := by simp
  mono := fun _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hm)
  sub s t := by rw [Nat.cast_add,mul_add,Real.exp_add]

@[expose] def LRprice (G : Geometry J A) (w : Weight) (F : Finset J → A) (L : ℝ) :=
  PerSite (fun X => (X.card:ℝ)*w.val (extent G X)*‖F X‖) L

@[expose] def farthest (G : Geometry J A) (i : J) (X : Finset J) := X.sup (G.d i)
@[expose] noncomputable def lrCharge (G : Geometry J A) (w : Weight) (i : J) (X : Finset J) :=
  (X.card:ℝ)*w.val (farthest G i X)

omit [Fintype J] [DecidableEq J] in
theorem lr_nonneg (G : Geometry J A) (w : Weight) (i : J) (X : Finset J) :
    0 ≤ lrCharge G w i X := mul_nonneg (Nat.cast_nonneg _) (w.pos _).le

omit [Fintype J] [DecidableEq J] in
theorem far_meet (i : J) (h : ¬Disjoint X Y) : farthest G i Y ≤ farthest G i X + extent G Y := by
  obtain ⟨j,hj,hj'⟩ := Finset.not_disjoint_iff.mp h
  exact Finset.sup_le fun y hy => (G.tri i j y).trans (Nat.add_le_add
    (Finset.le_sup (f:=G.d i) hj) (extent_bound G hj' hy))

theorem touch_charge (p : LRprice G w F L) (i : J) (X : Finset J) :
    (∑ Y with ¬Disjoint X Y, lrCharge G w i Y * ‖F Y‖) ≤ lrCharge G w i X * L := by
  have nn (Y : Finset J) : 0 ≤ (Y.card:ℝ)*w.val (extent G Y)*‖F Y‖ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (w.pos _).le) (norm_nonneg _)
  have t := mul_le_mul_of_nonneg_left (touching_sum nn p X) (w.pos (farthest G i X)).le
  unfold lrCharge; rw [mul_comm (X.card:ℝ),mul_assoc (w.val _)]
  apply le_trans _ t; rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro Y hy
  have c := (w.mono (far_meet (G:=G) i (Finset.mem_filter.mp hy).2)).trans (w.sub _ _)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c (Nat.cast_nonneg Y.card))
    (norm_nonneg (F Y))).trans_eq (by ring)

@[expose] noncomputable def massLR (G : Geometry J A) (w : Weight) (i : J) (b : Finset J → ℝ) :=
  ∑ X, lrCharge G w i X * b X
@[expose] noncomputable def touchMass (b : Finset J → ℝ) (Y : Finset J) := ∑ X with ¬Disjoint Y X, b X
@[expose] noncomputable def probeSource (F : Finset J → A) (S : Finset J) (x : A) (Y : Finset J) :=
  if Disjoint S Y then (0:ℝ) else 2*‖x‖*‖F Y‖

theorem source_total (p : LRprice G w F L) (i : J) (S : Finset J) (x : A) :
    massLR G w i (probeSource F S x) ≤ 2*‖x‖*(lrCharge G w i S * L) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (touch_charge p i S) (by positivity : 0 ≤ 2*‖x‖))
  rw [Finset.mul_sum,Finset.sum_filter]; apply Finset.sum_le_sum; intro Y _
  by_cases h : Disjoint S Y
  · simp [probeSource,h]
  · simp only [probeSource,h,ite_false,not_false_eq_true,ite_true]; exact le_of_eq (by ring)

theorem feedback_total (p : LRprice G w F L) (i : J) (hb : ∀ X, 0 ≤ b X) :
    massLR G w i (fun Y => 2*‖F Y‖*touchMass b Y) ≤ 2*L*massLR G w i b := by
  unfold massLR touchMass
  simp only [Finset.mul_sum,Finset.sum_filter]
  rw [Finset.sum_comm]; apply Finset.sum_le_sum; intro X _
  have d := mul_le_mul_of_nonneg_right (touch_charge p i X) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hb X))
  apply le_trans _ (d.trans_eq (by ring))
  rw [Finset.sum_mul,Finset.sum_filter]; apply Finset.sum_le_sum; intro Y _
  by_cases h : Disjoint X Y
  · simp [h,h.symm]
  · have h' : ¬Disjoint Y X := fun e => h e.symm
    simp only [h,h',not_false_eq_true,ite_true]; exact le_of_eq (by ring)

/-- The factor 4 is a convenient speed slack; it absorbs half of the weighted
peak sum. In particular the number of supports is absent from the bound. -/
theorem peaks_total (p : LRprice G w F L) (i : J) (S : Finset J) (x : A) (hv : 0 < v) (speed : 4*L ≤ v)
    (hb : ∀ X, 0 ≤ b X) (bound : ∀ Y, b Y ≤ probeSource F S x Y + 2*‖F Y‖*touchMass b Y/v) :
    massLR G w i b ≤ 4*‖x‖*(lrCharge G w i S * L) := by
  have t : massLR G w i b ≤ massLR G w i (probeSource F S x) +
      massLR G w i (fun Y => 2*‖F Y‖*touchMass b Y)/v := by
    unfold massLR; rw [Finset.sum_div,← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro Y _
    rw [mul_div_assoc,← mul_add]; exact mul_le_mul_of_nonneg_left (bound Y) (lr_nonneg _ _ _ _)
  have n : 0 ≤ massLR G w i b := Finset.sum_nonneg fun X _ => mul_nonneg (lr_nonneg _ _ _ _) (hb X)
  have h : massLR G w i (fun Y => 2*‖F Y‖*touchMass b Y)/v ≤ massLR G w i b/2 := by
    rw [div_le_iff₀ hv]; apply (feedback_total p i hb).trans
    linarith only [mul_le_mul_of_nonneg_right speed n]
  linarith only [t,h,source_total p i S x]

#print axioms touch_charge
#print axioms feedback_total
#print axioms peaks_total
end RTwo
