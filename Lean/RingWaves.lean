module

public import RingModes

public section
namespace RTwo
namespace SpinRing
open Real Symm Stats
variable {N : ℕ} [NeZero N] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : Op H} {l d : ℝ} (Y : ZMod N → Op H)

@[expose] noncomputable def wave (k : ZMod N) := ∑ j : ZMod N, chi (k*j) • Y j
@[expose] def Walk (K : Op H) (l d : ℝ) : Prop := ∀ j,
  K * Y j = (l+d) • Y j - (l/2) • (Y (j-1) + Y (j+1))

set_option maxHeartbeats 900000 in
theorem wave_shift (k a : ZMod N) :
    (∑ j, chi (k*j) • Y (j+a)) = chi (-(k*a)) • wave Y k := by
  rw [wave,Finset.smul_sum]; apply Fintype.sum_equiv (Equiv.addRight a); intro j
  rw [show Equiv.addRight a j = j+a from rfl,smul_smul,← chi_add,
    show -(k*a)+k*(j+a) = k*j by ring]

theorem reconstruct : (∑ k, wave Y k) = (N:ℂ) • Y 0 := by
  unfold wave; rw [Finset.sum_comm]; simp only [← Finset.sum_smul,orthogonal,ite_smul,zero_smul]
  simp

theorem wave_hop (k : ZMod N) :
    (∑ j, chi (k*j) • (Y (j-1) + Y (j+1))) = (2*cos (momentum k)) • wave Y k := by
  simp only [smul_add,Finset.sum_add_distrib,sub_eq_add_neg,wave_shift,mul_one,mul_neg,neg_neg]
  rw [← add_smul,chi_pair,Complex.coe_smul]

theorem diagonal_walk (h : Walk Y K l d) (k : ZMod N) : K * wave Y k = (freq l k + d) • wave Y k := by
  conv_lhs => rw [wave,Finset.mul_sum]; simp only [mul_smul_comm,h _,smul_sub,smul_comm (chi _) (_:ℝ),
      Finset.sum_sub_distrib,← Finset.smul_sum]
  rw [wave_hop,wave,smul_smul,← sub_smul]; unfold freq; congr 1; ring

theorem pick (X Z : Op H) (h : ∀ j, X * Y j = if j = 0 then Z else 0) (k : ZMod N) :
    X * wave Y k = Z := by
  rw [wave,Finset.mul_sum]; simp only [mul_smul_comm,h,smul_ite,smul_zero]; simp [chi_zero]

variable [CompleteSpace H] [FiniteDimensional ℂ H]

/-- No simplicity assumption on the dispersion. This computes the measure
on a localized column without diagonalizing the rest of the space. -/
theorem walk_measure (ak : star K = K) (h : Walk Y K l d) (X Z : Op H)
    (init : ∀ j, X * Y j = if j = 0 then Z else 0) (f : ℝ → ℝ) :
    X * (calcReal K f * Y 0) = ((∑ k : ZMod N, f (freq l k+d)) / (N:ℝ)) • Z := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have e : (N:ℝ) • (X * (calcReal K f * Y 0)) = (∑ k : ZMod N, f (freq l k+d)) • Z := by
    rw [← mul_smul_comm,← mul_smul_comm,← Complex.coe_smul,Complex.ofReal_natCast,← reconstruct Y,Finset.mul_sum,Finset.mul_sum,
      Finset.sum_smul]
    apply Finset.sum_congr rfl; intro k _
    rw [calc_eigen ak f (diagonal_walk Y h k),mul_smul_comm,pick Y X Z init]
  rw [div_eq_inv_mul,mul_smul,← e,inv_smul_smul₀ hn]

#print axioms reconstruct
#print axioms diagonal_walk
#print axioms walk_measure
end SpinRing
end RTwo
