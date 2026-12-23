module

public import RampCross

public section
namespace RTwo
namespace Ramp
open Symm

theorem mid_unit (x : ℝ) : 0 ≤ mid x ∧ mid x ≤ 1 := by
  by_cases h : inside x
  · rw [mid,ite_eq_left h]; exact ⟨h.1.le,h.2.le⟩
  · simp [mid,h]

theorem rev_unit (x : ℝ) : 0 ≤ rev x ∧ rev x ≤ 1 := by
  by_cases h : inside x
  · rw [rev,ite_eq_left h]; exact ⟨sub_nonneg.mpr h.2.le,sub_le_self _ h.1.le⟩
  · simp [rev,h]

theorem mark_unit (x : ℝ) : 0 ≤ mark x ∧ mark x ≤ 1 := by unfold mark; split <;> norm_num

theorem product_unit (x : ℝ) : 0 ≤ mid x * rev x ∧ mid x * rev x ≤ 1 :=
  ⟨mul_nonneg (mid_unit x).1 (rev_unit x).1,(mul_le_of_le_one_left (rev_unit x).1
    (mid_unit x).2).trans (rev_unit x).2⟩

variable {K H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : K → Op H} (sp : Resolution P)
include sp

theorem core_bound : Costs P core 6 := by
  have a := separated sp zero_lt_one zero_lt_one (f:=fun x => mid x * rev x) product_unit mark_unit
  have b := separated sp zero_lt_one zero_lt_one mid_unit rev_unit
  have c := (a.add (Costs.swap sp a)).mul (show (0:ℝ) ≤ 2 by norm_num)
  have d := (c.add b).add (Costs.swap sp b)
  have e : core = fun x y => 2 * (mid x * rev x * mark y + mid y * rev y * mark x) +
      mid x * rev y + mid y * rev x := by funext x y; unfold core; ring
  rw [e]; exact d.increase (by norm_num)

theorem corner_bound : Costs P corner 50 := by
  have t := edge_bound sp
  exact ((t.add (t.relabel fun x => 1-x)).add (gap_bound sp)).increase (by norm_num)

theorem divided_bound : Costs P divided 106 := by
  have c := corner_bound sp
  exact (((core_bound sp).add c).add (Costs.swap sp c)).increase (by norm_num)

theorem comm_entry (e : K → ℝ) (X : Op H) (i j : K) :
    P i * bracket (spectral P e) X * P j = (e i - e j) • (P i * X * P j) := by
  rw [bracket,mul_sub,sub_mul,← mul_assoc (P i) (spectral P e),spectral_row sp,
    smul_mul_assoc,smul_mul_assoc,← mul_assoc (P i) X (spectral P e),
    mul_assoc _ (spectral P e) (P j),spectral_col sp,mul_smul_comm,sub_smul]

theorem act_comm (e : K → ℝ) (X : Op H) :
    act P e divided (bracket (spectral P e) X) = bracket (spectral P (rise ∘ e)) X := by
  let Y := bracket (spectral P (rise ∘ e)) X
  calc
    _ = ∑ i, ∑ j, P i * Y * P j := by
      unfold act Y
      simp only [comm_entry sp,smul_smul,scalar_identity,Function.comp_apply]
    _ = _ := by rw [show ∑ i, ∑ j, P i * Y * P j = Y by
                   simp only [← Finset.mul_sum,sp.full,mul_one,← Finset.sum_mul,one_mul]]

theorem rise_cost (e : K → ℝ) (X : Op H) :
    ‖bracket (spectral P (rise ∘ e)) X‖ ≤ 106 * ‖bracket (spectral P e) X‖ := by
  rw [← act_comm sp]; exact divided_bound sp e _

#print axioms divided_bound
#print axioms act_comm
#print axioms rise_cost
end Ramp
end RTwo
