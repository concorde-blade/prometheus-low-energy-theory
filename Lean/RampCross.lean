module

public import RampShape

public section
namespace RTwo
namespace Ramp
open Symm

@[expose] noncomputable def low (x : ℝ) := if x ≤ 0 then 1/(1-x) else 0
@[expose] noncomputable def high (x : ℝ) := if 1 ≤ x then 1/x else 0
@[expose] noncomputable def value (x : ℝ) := if inside x then cubic x else 0

theorem low_span (x : ℝ) : 0 ≤ low x ∧ low x ≤ 1 := by
  unfold low; split
  · have h : 0 < 1-x := by linarith
    exact ⟨by positivity,(div_le_one h).mpr (by linarith)⟩
  · norm_num

theorem high_span (x : ℝ) : 0 ≤ high x ∧ high x ≤ 1 := by
  unfold high; split
  · have h : 0 < x := by linarith
    exact ⟨by positivity,(div_le_one h).mpr (by linarith)⟩
  · norm_num

theorem edge_factor (x y : ℝ) : edge x y * (1 - low x * rev y) = low x * value y := by
  by_cases a : x ≤ 0
  · by_cases b : inside y
    · have p : 0 < y-x := by linarith only [a,b.1]
      have q : 0 < 1-x := by linarith only [a]
      simp only [edge,low,rev,value,a,b,and_self,ite_true]; field_simp; ring
    · simp [edge,value,b]
  · simp [edge,low,a]

theorem edge_ratio (x y : ℝ) (h : edge x y ≠ 0) : 0 ≤ low x * rev y ∧ low x * rev y < 1 := by
  have b : inside y := by by_contra z; exact h (by simp [edge,z])
  rw [rev,ite_eq_left b]
  exact ⟨mul_nonneg (low_span x).1 (sub_nonneg.mpr b.2.le),
    (mul_le_of_le_one_left (sub_nonneg.mpr b.2.le) (low_span x).2).trans_lt (sub_lt_self _ b.1)⟩

theorem edge_price (n : ℕ) (y : ℝ) :
    0 ≤ value y * rev y ^ n ∧ value y * rev y ^ n ≤ 12 * price n ^ 2 := by
  by_cases h : inside y
  · simp only [value,rev,h,ite_true,cubic]
    have a : 0 ≤ 1-y := sub_nonneg.mpr h.2.le
    have b : 0 ≤ 3-2*y := by linarith only [h.2]
    have t := two_factors a (sub_le_self _ h.1.le) n
    rw [sub_sub_cancel] at t
    refine ⟨by positivity,?_⟩
    linarith only [t,mul_nonneg (pow_nonneg h.1.le 3) (pow_nonneg a n)]
  · rw [value,ite_eq_right h,zero_mul]; exact ⟨le_rfl,by positivity⟩

theorem gap_factor (x y : ℝ) : gap x y * (1 - (1-low x)*(1-high y)) = low x * high y := by
  by_cases a : x ≤ 0
  · by_cases b : 1 ≤ y
    · have p : 0 < y-x := by linarith only [a,b]
      have q : 0 < 1-x := by linarith only [a]
      have u : 0 < y := by linarith only [b]
      simp only [gap,low,high,a,b,and_self,ite_true]; field_simp; ring
    · simp [gap,high,b]
  · simp [gap,low,a]

theorem gap_ratio (x y : ℝ) (h : gap x y ≠ 0) :
    0 ≤ (1-low x)*(1-high y) ∧ (1-low x)*(1-high y) < 1 := by
  have b : 1 ≤ y := by by_contra z; exact h (by simp [gap,z])
  have hp : 0 < high y := by rw [high,ite_eq_left b]; exact one_div_pos.mpr (zero_lt_one.trans_le b)
  have n := sub_nonneg.mpr (high_span y).2
  exact ⟨mul_nonneg (sub_nonneg.mpr (low_span x).2) n,
    (mul_le_of_le_one_left n (sub_le_self _ (low_span x).1)).trans_lt (sub_lt_self _ hp)⟩

theorem gap_price {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1) (n : ℕ) :
    0 ≤ x * (1-x)^n ∧ x * (1-x)^n ≤ price n := by
  have a := sub_nonneg.mpr h.2
  have b := one_factor a (sub_le_self _ h.1) n
  rw [sub_sub_cancel] at b
  exact ⟨mul_nonneg h.1 (pow_nonneg a _),b⟩

variable {K H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : K → Op H} (sp : Resolution P)
include sp

theorem edge_bound : Costs P edge 24 := by
  rw [show (24:ℝ) = 2*12 by norm_num]
  apply series_cost sp low rev low value (fun _ => 1) (fun n => 12 * price n ^ 2) edge_ratio edge_factor
    (fun _ => zero_lt_one) (fun n => by have := price_pos n; positivity) _ edge_price 12 (by norm_num)
    (fun n => by rw [one_mul])
  intro n x; rw [← pow_succ']; exact ⟨pow_nonneg (low_span _).1 _,pow_le_one₀ (low_span _).1 (low_span _).2⟩

theorem gap_bound : Costs P gap 2 := by
  exact (series_cost sp (fun x => 1-low x) (fun y => 1-high y) low high price price gap_ratio gap_factor
    price_pos price_pos (fun n x => gap_price (low_span x) n) (fun n y => gap_price (high_span y) n)
    1 zero_le_one (fun n => by rw [one_mul,sq])).increase (by norm_num)

#print axioms edge_bound
#print axioms gap_bound
end Ramp
end RTwo
