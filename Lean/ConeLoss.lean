module

public import TimeMesh

public section
namespace RTwo
open ROne
variable {δ κ c w v : ℝ}

theorem root_domination (a : ℝ) (ha : 0 ≤ a) : Real.sqrt a ≤ a+1 := by
  nlinarith [Real.sq_sqrt ha,sq_nonneg (Real.sqrt a-1)]

theorem short_mesh (hw : 0 < w) (speed : v ≤ κ*w) (small : c ≤ 1/12)
    (h : ℕ) (s : ℝ) (early : 12*κ*|s| ≤ h) :
    shortCone v (s/w) h ≤ Real.exp (2-2*c*Real.sqrt h) := by
  have n : (h:ℝ) ≤ 3*↑((h-1)/3)+3 := by exact_mod_cast (show h ≤ 3*((h-1)/3)+3 by omega)
  have t : 2*v*|s/w| ≤ 2*κ*|s| := by
    rw [abs_div,abs_of_pos hw,← mul_div_assoc,div_le_iff₀ hw]
    linarith only [mul_le_mul_of_nonneg_right speed (abs_nonneg s)]
  apply (min_le_right _ _).trans; apply Real.exp_le_exp.mpr
  linarith only [n,t,early,mul_le_mul_of_nonneg_right small (Real.sqrt_nonneg h),
    root_domination h (Nat.cast_nonneg h)]

theorem cone_to_root (hw : 0 < w) (speed : v ≤ κ*w) (hk : 0 ≤ κ) (hd : 0 ≤ δ)
    (small : c ≤ 1/12) (rate : 2*c*Real.sqrt (12*κ) ≤ δ) (hc : 0 < c) (h : ℕ) (s : ℝ) :
    shortCone v (s/w) h ≤ Real.exp (δ*Real.sqrt |s|) * Real.exp 2 * Real.exp (-(2*c*Real.sqrt h)) := by
  rw [← Real.exp_add,← Real.exp_add]
  rcases le_total (12*κ*|s|) (h:ℝ) with early | late
  · apply (short_mesh hw speed small h s early).trans; apply Real.exp_le_exp.mpr
    linarith only [show 0 ≤ δ*Real.sqrt |s| by positivity]
  · apply (min_le_left _ _).trans; apply Real.one_le_exp_iff.mpr
    have z := Real.sqrt_le_sqrt late
    rw [Real.sqrt_mul (by positivity)] at z
    linarith only [mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 2*c),
      mul_le_mul_of_nonneg_right rate (Real.sqrt_nonneg |s|)]

theorem root_polynomial (hc : 0 < c) (p h : ℕ) :
    ((h:ℝ)+1)^p * Real.exp (-(c*Real.sqrt h)) ≤ budget p c := by
  apply (ROne.tail_price p h hc).trans
  apply mul_le_of_le_one_right (budget_pos p hc).le
  exact (sub_le_self _ (by positivity)).trans (by rw [div_le_iff₀ (by positivity)]; simp)

@[expose] noncomputable def coneCost (p : ℕ) (c : ℝ) := Real.exp 2 * budget p c

theorem coneCost_pos (p : ℕ) (hc : 0 < c) : 0 < coneCost p c :=
  mul_pos (Real.exp_pos _) (budget_pos _ hc)

/-- Only the ratio between velocity and bandwidth is charged. No positive
lower bound on the narrow bandwidth independent of the coupling is used. -/
theorem weighted_cone (hw : 0 < w) (speed : v ≤ κ*w) (hk : 0 ≤ κ) (hd : 0 ≤ δ)
    (small : c ≤ 1/12) (rate : 2*c*Real.sqrt (12*κ) ≤ δ) (hc : 0 < c) (p h : ℕ) (s : ℝ) :
    ((h:ℝ)+1)^p * shortCone v (s/w) h ≤
    Real.exp (δ*Real.sqrt |s|) * coneCost p c * Real.exp (-(c*Real.sqrt h)) := by
  apply (mul_le_mul_of_nonneg_left (cone_to_root hw speed hk hd small rate hc h s) (by positivity : 0 ≤ ((h:ℝ)+1)^p)).trans
  rw [show -(2*c*Real.sqrt h) = -(c*Real.sqrt h) + -(c*Real.sqrt h) by ring,Real.exp_add,coneCost]
  have z := mul_le_mul_of_nonneg_left (root_polynomial hc p h)
    (by positivity : 0 ≤ Real.exp (δ*Real.sqrt |s|) * Real.exp 2 * Real.exp (-(c*Real.sqrt h)))
  exact le_trans (le_of_eq (by ring)) (z.trans (le_of_eq (by ring)))

#print axioms cone_to_root
#print axioms weighted_cone
end RTwo
