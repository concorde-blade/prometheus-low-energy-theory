module

public import PulseGrid

public section
namespace RTwo
namespace PulseGrid

theorem raw_real (n r : ℕ) (x : ℝ) : star (raw n r x) = raw n r x := by
  simp only [raw,star_sum,star_mul,← phase_neg,Complex.star_def,Complex.conj_ofReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [gap_opposite n j k,pulse_even,neg_mul,neg_neg,mul_comm]

theorem raw_even (n r : ℕ) (x : ℝ) : raw n r (-x) = raw n r x := by
  unfold raw; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [gap_opposite n j k,pulse_even,neg_mul,mul_neg,neg_neg]

theorem raw_bound (n : ℕ) (x : ℝ) : ‖raw n (4*n) x‖ ≤ mass n := by
  apply (norm_sum_le _ _).trans; apply Finset.sum_le_sum; intro j _
  apply (norm_sum_le _ _).trans; apply Finset.sum_le_sum; intro k _
  rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pulse_nonneg _ _)]

theorem symbol_real (n : ℕ) (x : ℝ) : (↑((mesh n).symbol x).re : ℂ) = (mesh n).symbol x := by
  apply Complex.conj_eq_iff_re.mp; rw [symbol_eq,map_div₀,Complex.conj_ofReal]
  rw [← Complex.star_def,raw_real]

theorem symbol_even (n : ℕ) (x : ℝ) : (mesh n).symbol (-x) = (mesh n).symbol x := by
  rw [symbol_eq,raw_even,symbol_eq]

theorem symbol_norm {n : ℕ} (hn : 0 < n) (x : ℝ) : ‖(mesh n).symbol x‖ ≤ 1 := by
  rw [symbol_eq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mass_pos hn),
    div_le_iff₀ (mass_pos hn),one_mul]
  exact raw_bound n x

theorem phase_cos (s : ℝ) : (2:ℂ) * ↑(Real.cos s) = phase s + phase (-s) := by
  rw [phase_neg,Complex.star_def]; apply Complex.ext <;>
    simp [Complex.mul_re,Complex.mul_im,phase,Complex.cos_ofReal_re,Complex.exp_ofReal_mul_I_re]; ring

theorem gate_shift (i : ℕ) (s x : ℝ) :
    (gate i s:ℂ) * phase (s*x) = phase (s*x)/2 + phase (s*(x+pitch i))/4 + phase (s*(x-pitch i))/4 := by
  rw [mul_add,sub_eq_add_neg,mul_add,mul_neg,phase_add,phase_add]
  have h := phase_cos (s*pitch i)
  unfold gate; rw [Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_ofNat]; linear_combination (phase (s*x)/4) * h

theorem raw_step (n r : ℕ) (x : ℝ) : raw n (r+1) x =
    raw n r x/2 + raw n r (x+pitch r)/4 + raw n r (x-pitch r)/4 := by
  simp only [raw,pulse_succ,Complex.ofReal_mul,mul_assoc,gate_shift,mul_add,mul_div_assoc',
    Finset.sum_add_distrib,Finset.sum_div]

#print axioms symbol_real
#print axioms symbol_norm
#print axioms raw_step
end PulseGrid
end RTwo
