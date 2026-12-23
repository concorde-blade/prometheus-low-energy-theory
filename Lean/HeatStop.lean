module

public import HeatDegree

public section
namespace RTwo
namespace Thermal
open ROne Symm Stats
variable {C rate β V g top δ : ℝ} {a d n : ℕ} {z : Schedule C a rate}
  {J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Q r : J → Op H} {G : Geometry J (Op H)} {W ρ : Op H}

@[expose] noncomputable def stopCost (z : Schedule C a rate) (d : ℕ) (V g top : ℝ) :=
  V * radiusCost z d top * entryFee z g top

theorem stopCost_nonneg (z : Schedule C a rate) (d : ℕ) (g : ℝ) (hv : 0 ≤ V) (ht : 0 ≤ top) :
    0 ≤ stopCost z d V g top := mul_nonneg (mul_nonneg hv (radiusCost_pos z d ht)) (entry_nonneg _ _ _)

omit [CompleteSpace H] in
theorem stop_column (growth : Growth G V d) (B : Matrix J J (Op H))
    (band : ∀ j i, z.radius n < (G.d j i:ℝ) → B j i = 0) (pay : ∀ j i, ‖B j i‖ ≤ entryFee z g top)
    (size : (3/2:ℝ)^n ≤ (1+6*top)*(1+β)) (i : J) :
    (∑ j, ‖B j i‖) ≤ stopCost z d V g top * (1+β)^degree d := by
  let s := ball G i ⌊z.radius n⌋₊
  have sub : (∑ j ∈ s, ‖B j i‖) = ∑ j, ‖B j i‖ := by
    apply Finset.sum_subset (Finset.subset_univ _); intro j _ out
    have k : ⌊z.radius n⌋₊ < G.d j i := by
      rw [G.symm]; exact lt_of_not_ge (fun le => out (mem_ball.mpr le))
    rw [band j i (Nat.lt_of_floor_lt k),norm_zero]
  rw [← sub]
  apply (Finset.sum_le_card_nsmul s _ (entryFee z g top) (fun j _ => pay j i)).trans
  rw [nsmul_eq_mul,stopCost,mul_right_comm (V*_) (entryFee _ _ _),mul_assoc V]
  apply mul_le_mul_of_nonneg_right _ (entry_nonneg _ _ _)
  exact (growth.2 i _).trans (mul_le_mul_of_nonneg_left (radius_bill z d n size) growth.1)

variable [FiniteDimensional ℂ H]

theorem paid_residual (hρ : density ρ) (u : W ∈ unitary (Op H)) (X Y : Op H) (E : ℝ)
    (h : ‖X*W-Y‖ ≤ E) : traceNorm (X*(W*ρ*star W)) ≤ traceNorm (Y*ρ)+E := by
  have k := norm_left (X*W-Y) ρ
  rw [norm_positive hρ.1,hρ.2,Complex.one_re,mul_one,sub_mul] at k
  rw [← mul_assoc,← mul_assoc]
  apply (norm_right _ _).trans
  have w : ‖star W‖ ≤ 1 := by apply complementary_norm (Y:=0); rw [(Stats.unit_star u).1,mul_zero,add_zero]
  apply (mul_le_of_le_one_right (norm_nn _) w).trans
  exact (show traceNorm (X*W*ρ) ≤ traceNorm (Y*ρ)+traceNorm (X*W*ρ-Y*ρ) from
    by simpa only [add_sub_cancel] using Stats.norm_add (Y*ρ) (X*W*ρ-Y*ρ)).trans (add_le_add le_rfl (k.trans h))

/-- At a site without a bad state no residual is billed. This avoids
replacing the thermal activity by the number of sites. -/
theorem stopped_bill (growth : Growth G V d) (stop : Stops G z g top δ Q r W)
    (hρ : density ρ) (u : W ∈ unitary (Op H)) (hd : 0 ≤ δ) (hb : 0 ≤ β) (ht : 0 ≤ top)
    (x : J → ℝ) (nn : ∀ j, 0 ≤ x j) (active : ∀ j, Q j ≠ 0 → weight β top ≤ x j) :
    bill (W*ρ*star W) Q ≤ stopCost z d V g top * (1+β)^degree d * bill ρ r + stopFactor*δ * ∑ j, x j := by
  obtain ⟨n,large,size⟩ := stopping_index z hb ht
  obtain ⟨B,band,pay,err⟩ := stop n
  have m := matrix_bill B (stop_column growth B band pay size) ρ r
  apply le_trans _ (add_le_add m le_rfl)
  rw [bill,bill,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro j _
  have coef := mul_nonneg stop_pos.le hd
  by_cases zero : Q j = 0
  · rw [zero,zero_mul]; have nz : traceNorm (0:Op H) = 0 := by
      exact le_antisymm (testing le_rfl (by intro Y _; simp)) (norm_nn _)
    rw [nz]; exact add_nonneg (norm_nn _) (mul_nonneg coef (nn _))
  apply paid_residual hρ u
  apply (err j).trans
  apply mul_le_mul_of_nonneg_left _ coef
  exact (Real.exp_le_exp.mpr (show -(z.u n/2) ≤ -β*top by nlinarith only [large,mul_nonneg hb ht])).trans
    (active j zero)

#print axioms stop_column
#print axioms paid_residual
#print axioms stopped_bill
end Thermal
end RTwo
