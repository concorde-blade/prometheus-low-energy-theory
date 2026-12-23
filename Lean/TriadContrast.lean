module

public import TriadPhase

public section
namespace RTwo
namespace Triad
open ROne Symm Relay Memory Stats Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Fin 3) ℂ H)

theorem intensity_drop (l : ℝ) : 1-intensity l = 2*l^2/(Flag.gap l*(Flag.gap l+1)) := by
  have p := Flag.gap_pos l; unfold intensity; field_simp; nlinarith only [Flag.gap_sq l]

theorem retained_ground (l : ℝ) :
    star (mixing b l) * initial b l * mixing b l = lineProj b 0 ∧
    keep b * probe b * keep b = probe b ∧
    compressed b l * lineProj b 0 = 0 ∧ middle b (l^2) * lineProj b 0 = 0 := by
  have u := (mixing_unit b l).1
  have k (s : ℝ) : middle b s * lineProj b 0 = 0 := by
    rw [middle,smul_mul_assoc,(line_resolution b).orth 1 0 (by decide),smul_zero]
  refine ⟨?_,by rw [(probe_kept b).2.1,(probe_kept b).2.2],by rw [exact_compression,k],k _⟩
  rw [initial,← mul_assoc,← mul_assoc,u,one_mul,mul_assoc,u,mul_one]

theorem compressed_error (l t : ℝ) :
    ‖correlation (lineProj b 0) (probe b) (compressed b l) t - correlation (initial b l) (probe b) (cost b l) t‖ =
      2*l^2/(Flag.gap l*(Flag.gap l+1)) := by
  have g := Flag.gap_pos l
  have d : 0 ≤ 1-intensity l := by rw [intensity_drop]; positivity
  rw [compressed_time,full_time,← one_mul (phase _),← mul_assoc, mul_one,← sub_mul,norm_mul,phase_norm,
    mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg d,intensity_drop]

theorem truncation_error (l : ℝ) : ‖middle b (l^2) - compressed b l‖ = 4*l^4/(Flag.gap l+1)^2 := by
  have g := Flag.gap_pos l
  rw [exact_compression,middle,middle,← sub_smul,norm_smul,Real.norm_eq_abs,drift,abs_of_nonneg (by positivity),
    Memory.cell,Flag.arrow_unit,mul_one]

/-- A norm-small Hamiltonian error is compatible with an order-one signal
error. The middle block here is the actual degree-two approximation. -/
theorem truncation_pair : Tendsto (fun l : ℝ => ‖middle b (l^2) - compressed b l‖/l^4) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun l => loss b l (delay l)) (𝓝[≠] 0) (𝓝 2) := by
  refine ⟨fourth_order.congr' ?_,phase_loss_limit b⟩
  filter_upwards with l; rw [truncation_error,drift]

#print axioms retained_ground
#print axioms compressed_error
#print axioms truncation_error
#print axioms truncation_pair
end Triad
end RTwo
