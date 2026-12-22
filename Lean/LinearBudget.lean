module

public import FilteredSource

public section
namespace RTwo
open ROne
variable {V top D l a b c x y : ℝ} {C : ℝ} {n : ℕ}

@[expose] noncomputable def lossFee (u : Uniform) (V top D : ℝ) :=
  detectorLoss u.V u.d u.t (u.g-u.η) (top+u.η) u.g (diffFee u) (errorFee u V top D)

@[expose] noncomputable def bandCost (u : Uniform) (V top D l : ℝ) :=
  detectorLoss u.V u.d u.t (u.g-u.η) (top+u.η) u.g (diffFee u*l) (errorFee u V top D*l)

theorem lossFee_nonneg (u : Uniform) (hv : 0 ≤ V) (htop : 0 ≤ top) (hD : 0 ≤ D) :
    0 ≤ lossFee u V top D := by
  have := gradeFee_pos u.hv u.d u.ht; have := diff_nonneg u
  have := err_nonneg u hv htop hD; unfold lossFee detectorLoss; positivity

theorem band_linear (u : Uniform) (V top D : ℝ) (hl : 0 < l) (h1 : l ≤ 1) :
    bandCost u V top D l ≤ lossFee u V top D * l := by
  have hd := diff_nonneg u
  have hm := gradeFee_pos u.hv u.d u.ht
  unfold bandCost lossFee detectorLoss
  rw [add_mul,mul_assoc (Real.sqrt _) _ l]
  apply add_le_add _ le_rfl
  rw [← mul_assoc, mul_right_comm _ l]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_of_le_one_right hd h1)) (mul_nonneg hm hd)) hl.le

@[expose] noncomputable def rangeLimit (u : Uniform) (V top D : ℝ) (z : Schedule C n u.t) :=
  min (u.cutoff z) (1/(1+|lossFee u V top D|))

theorem range_pos (u : Uniform) (V top D : ℝ) (z : Schedule C n u.t) :
    0 < rangeLimit u V top D z := lt_min (u.cutoff_pos z) (by positivity)

theorem small_band (u : Uniform) (V top D : ℝ) (z : Schedule C n u.t)
    (hl : 0 < l) (small : l < rangeLimit u V top D z) :
    l < u.cutoff z ∧ l ≤ 1 ∧ bandCost u V top D l ≤ 1 := by
  obtain ⟨h,h'⟩ := lt_min_iff.mp small
  have h1 := (lt_min_iff.mp (lt_min_iff.mp h).2).1.le
  refine ⟨h,h1,(band_linear u V top D hl h1).trans ?_⟩
  rw [lt_div_iff₀ (by positivity)] at h'
  linarith only [h',hl,mul_le_mul_of_nonneg_right (le_abs_self (lossFee u V top D)) hl.le]

@[expose] noncomputable def combine (a b : ℝ) := a+b+a*b

theorem combine_pos (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ combine a b := by unfold combine; positivity

theorem combine_linear (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 < l) (h1 : l ≤ 1) :
    (1+a*l)*(1+b*l) ≤ 1+combine a b*l := by
  unfold combine
  linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ a*b*l by positivity)]

theorem decrease_factor (ha : 0 ≤ a) (hx : 0 ≤ x) (h : x ≤ (1+a)*y) : (1-a)*x ≤ y := by
  apply le_of_mul_le_mul_left _ (show 0 < 1+a by positivity)
  linarith only [mul_nonneg (sq_nonneg a) hx,h]

/-- No exponential in the number of factors depending on the volume.
All three numerical prices are fixed before the finite model. -/
theorem three_prices (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hl : 0 < l) (h1 : l ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (bound : x ≤ (1+a*l)*((1+b*l)*((1+c*l)*y))) :
    (1-combine a (combine b c)*l)*x ≤ y := by
  apply decrease_factor (mul_nonneg (combine_pos ha (combine_pos hb hc)) hl.le) hx
  rw [← mul_assoc (1+b*l),← mul_assoc (1+a*l)] at bound
  apply bound.trans
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (combine_linear hb hc hl h1)
    (by positivity)).trans (combine_linear ha (combine_pos hb hc) hl h1)) hy

@[expose] noncomputable def flowPrice (u : Uniform) (z : Schedule C n u.t) :=
  (z.total*Real.exp z.total)*(|u.finalCost| *Real.exp z.b)

theorem flowPrice_nonneg (u : Uniform) (z : Schedule C n u.t) : 0 ≤ flowPrice u z := by
  have := z.total_nonneg; unfold flowPrice; positivity

theorem flow_linear (u : Uniform) (z : Schedule C n u.t) (hk : 1 ≤ u.k) (hl : 0 < l) (h1 : l ≤ 1) :
    (z.total*Real.exp z.total)*(u.finalCost*l^u.k*Real.exp z.b) ≤ flowPrice u z*l := by
  unfold flowPrice; rw [mul_assoc _ _ l,mul_right_comm _ _ l]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_abs_self _) (power_linear hk hl h1) (by positivity) (abs_nonneg _))
    (Real.exp_pos _).le) (mul_nonneg z.total_nonneg (Real.exp_pos _).le)

@[expose] noncomputable def comparisonFee (u : Uniform) (V top D : ℝ) (z : Schedule C n u.t) :=
  combine (flowPrice u z) (combine |u.schurCost top| (4 * lossFee u V top D))

#print axioms small_band
#print axioms three_prices
#print axioms flow_linear
end RTwo
