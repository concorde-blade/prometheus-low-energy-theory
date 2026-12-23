module

public import GridSummation

public section
namespace RTwo
namespace PulseGrid
open ROne

@[expose] noncomputable def timeBudget := 16 * Real.exp (2*pulseRate) * budget 1 pulseRate

theorem timeBudget_pos : 0 < timeBudget := by
  have := budget_pos 1 pulseRate_pos; unfold timeBudget; positivity

theorem pulse_weight {s : ℝ} {n : ℕ} (bound : |s| ≤ 2*n) :
    pulse (4*n) s * ((1+|s|) * Real.exp (pulseRate*Real.sqrt |s|)) ≤
      Real.exp (2*pulseRate) * envelope pulseRate |s| := by
  apply (mul_le_mul_of_nonneg_right (pulse_tail bound) (by positivity :
    0 ≤ (1+|s|) * Real.exp (pulseRate*Real.sqrt |s|))).trans
  unfold envelope
  rw [show -(2*pulseRate*Real.sqrt |s|) = -(pulseRate*Real.sqrt |s|) + -(pulseRate*Real.sqrt |s|) by ring,
    Real.exp_add,Real.exp_neg]
  exact le_of_eq (by field_simp)

theorem raw_moment {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ Finset.range (length n), ∑ k ∈ Finset.range (length n),
      pulse (4*n) (gap n j k) * ((1+|gap n j k|) * Real.exp (pulseRate*Real.sqrt |gap n j k|))) ≤
    timeBudget * mass n := by
  have h (j : ℕ) (hj : j ∈ Finset.range (length n)) :=
    mul_le_mul_of_nonneg_left (envelope_row hn (Finset.mem_range.mp hj) pulseRate_pos) (Real.exp_pos (2*pulseRate)).le
  apply le_trans _ (mul_le_mul_of_nonneg_left (mass_bound hn) timeBudget_pos.le)
  apply le_trans _ ((Finset.sum_le_sum h).trans (le_of_eq (by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,length,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,timeBudget]
    ring)))
  apply Finset.sum_le_sum; intro j hj; rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro k hk
  exact pulse_weight (gap_bound hn (Finset.mem_range.mp hj) (Finset.mem_range.mp hk))

/-- Uniform absolute time moment, with a full linear factor kept for
Duhamel terms. In particular it is not a bound only on the signed sum. -/
theorem mesh_charge {n : ℕ} (hn : 0 < n) : (mesh n).charge pulseRate ≤ timeBudget := by
  have hm := mass_pos hn
  simp only [TimeMesh.charge,mesh,Finset.sum_product,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans _ ((div_le_iff₀ hm).mpr (raw_moment hn))
  simp only [Finset.sum_div]
  apply Finset.sum_le_sum; intro j _; apply Finset.sum_le_sum; intro k _
  rw [abs_of_nonneg (div_nonneg (pulse_nonneg _ _) hm.le),div_mul_eq_mul_div]

#print axioms raw_moment
#print axioms mesh_charge
end PulseGrid
end RTwo
