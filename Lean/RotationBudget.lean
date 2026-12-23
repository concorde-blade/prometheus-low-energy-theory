module

public import RegionElimination

public section
namespace RTwo
open ROne
variable {g C l β : ℝ} {k m : ℕ}

/-- A whole unit of the cardinality/diameter rate is spent at each stage.
All constants here are independent of the graph and of the local spectra. -/
@[expose] noncomputable def stageFactor (g C : ℝ) := 4 * (2/g*C) * Real.exp 1
@[expose] noncomputable def advance (g C : ℝ) (k : ℕ) :=
  max (max (6*C) (2/g*C)) (max (24*stageFactor g C*C) (24*stageFactor g C^(k+1)*C+2*C))
@[expose] noncomputable def stageRadius (g C : ℝ) := (2*(1+stageFactor g C))⁻¹

theorem stageFactor_nonneg (hg : 0 < g) (hc : 0 ≤ C) : 0 ≤ stageFactor g C := by
  unfold stageFactor; positivity

theorem stageRadius_pos (hg : 0 < g) (hc : 0 ≤ C) : 0 < stageRadius g C := by
  have := stageFactor_nonneg hg hc; unfold stageRadius; positivity

theorem six_le (g C : ℝ) (k : ℕ) : 6*C ≤ advance g C k := (le_max_left _ _).trans (le_max_left _ _)

theorem gen_le (g C : ℝ) (k : ℕ) : 2/g*C ≤ advance g C k := (le_max_right _ _).trans (le_max_left _ _)

theorem advance_ge (hc : 0 ≤ C) (g : ℝ) (k : ℕ) : C ≤ advance g C k :=
  (by linarith only [hc] : C ≤ 6*C).trans (six_le g C k)

theorem advance_nonneg (hc : 0 ≤ C) (g : ℝ) (k : ℕ) : 0 ≤ advance g C k := hc.trans (advance_ge hc g k)

theorem fee_power (g C β l : ℝ) (m : ℕ) :
    speed (β+1) β (2/g*(C*l^m)) = stageFactor g C*l^m := by
  unfold speed stageFactor; rw [add_sub_cancel_left,inv_one]; ring

theorem weak_power (hl : 0 ≤ l) (lt : l ≤ 1) (mpos : 1 ≤ m) : l^m ≤ l := by
  simpa only [pow_one] using pow_le_pow_of_le_one hl lt mpos

theorem valid_rotation (hg : 0 < g) (hc : 0 ≤ C) (hl : 0 ≤ l) (lt : l ≤ 1)
    (mpos : 1 ≤ m) (small : l < stageRadius g C) : speed (β+1) β (2/g*(C*l^m)) ≤ 1/2 := by
  rw [fee_power]
  have z := stageFactor_nonneg hg hc
  apply (mul_le_mul_of_nonneg_left (weak_power hl lt mpos) z).trans
  have p : 0 < 2 * (1 + stageFactor g C) := by positivity
  rw [stageRadius,← one_div,lt_div_iff₀ p] at small; linarith only [hl,small]

theorem next_price (hl : 0 ≤ l) (g C β : ℝ) (m k : ℕ) :
    4*speed (β+1) β (2/g*(C*l^m))*(6*C*l) ≤ advance g C k*l^(m+1) := by
  have t : 24*stageFactor g C*C ≤ advance g C k := (le_max_left _ _).trans (le_max_right _ _)
  rw [fee_power]; apply le_trans _ (mul_le_mul_of_nonneg_right t (pow_nonneg hl _))
  rw [pow_succ]; exact le_of_eq (by ring)

theorem next_error (hg : 0 < g) (hc : 0 ≤ C) (hl : 0 ≤ l) (lt : l ≤ 1)
    (mpos : 1 ≤ m) (β : ℝ) (k : ℕ) :
    4*speed (β+1) β (2/g*(C*l^m))^(k+1)*(6*C*l)+2*(C*l^(k+1)) ≤ advance g C k*l^(k+1) := by
  have t : 24*stageFactor g C^(k+1)*C+2*C ≤ advance g C k := (le_max_right _ _).trans (le_max_right _ _)
  have p := stageFactor_nonneg hg hc
  rw [fee_power,mul_pow]
  have b : (l^m)^(k+1) * l ≤ l^(k+1) := (mul_le_of_le_one_right (by positivity) lt).trans
    (pow_le_pow_left₀ (by positivity) (weak_power hl lt mpos) _)
  apply le_trans _ (mul_le_mul_of_nonneg_right t (pow_nonneg hl _))
  have h := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 24*stageFactor g C^(k+1)*C)
  linarith only [h]

@[expose] noncomputable def finalPrice (g : ℝ) (k : ℕ) : ℕ → ℝ → ℝ
  | 0, C => C
  | n+1, C => finalPrice g k n (advance g C k)

@[expose] noncomputable def rotationRadius (g : ℝ) (k : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, C => min (stageRadius g C) (rotationRadius g k n (advance g C k))

theorem finalPrice_ge (g : ℝ) (k n : ℕ) (hc : 0 ≤ C) : C ≤ finalPrice g k n C := by
  induction n generalizing C with
  | zero => exact le_rfl
  | succ n ih => exact (advance_ge hc g k).trans (ih (advance_nonneg hc g k))

theorem rotationRadius_pos (hg : 0 < g) (hc : 0 ≤ C) (k n : ℕ) : 0 < rotationRadius g k n C := by
  induction n generalizing C with
  | zero => exact zero_lt_one
  | succ n ih => exact lt_min (stageRadius_pos hg hc) (ih (advance_nonneg hc g k))

#print axioms valid_rotation
#print axioms next_price
#print axioms next_error
#print axioms rotationRadius_pos
end RTwo
