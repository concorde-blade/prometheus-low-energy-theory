module

public import TriadCorrelation

public section
namespace RTwo
namespace Triad
open ROne Symm Relay Memory Stats Filter Topology

@[expose] noncomputable def delay (l : ℝ) := Real.pi / (l^2-offset l)

theorem drift (l : ℝ) : l^2-offset l = 4*l^4/(Flag.gap l+1)^2 := by
  have pos := Flag.gap_pos l
  have id : (Flag.gap l-1)*(Flag.gap l+1) = 4*l^2 := by nlinarith only [Flag.gap_sq l]
  have e : l^2-offset l = (Flag.gap l-1)^2/4 := by unfold offset Flag.bottom; nlinarith only [Flag.gap_sq l]
  rw [e,eq_div_iff (by positivity : (Flag.gap l+1)^2 ≠ 0)]
  calc
    _ = ((Flag.gap l-1)*(Flag.gap l+1))^2/4 := by ring
    _ = _ := by rw [id]; ring

theorem drift_pos {l : ℝ} (h : l ≠ 0) : 0 < l^2-offset l := by
  have p := Flag.gap_pos l; rw [drift]; positivity

theorem fourth_order : Tendsto (fun l : ℝ => (l^2-offset l)/l^4) (𝓝[≠] 0) (𝓝 1) := by
  have r := (Flag.gap_at_zero.add_const 1).pow 2
  have p : Tendsto (fun l => 4/(Flag.gap l+1)^2) (𝓝 0) (𝓝 (4/((1:ℝ)+1)^2)) :=
    tendsto_const_nhds.div r (by norm_num)
  norm_num at p
  apply (p.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with l h
  change l ≠ 0 at h; have pos := Flag.gap_pos l
  rw [drift]; field_simp

theorem opposite {l : ℝ} (h : l ≠ 0) : phase (delay l*l^2) = -phase (delay l*offset l) := by
  have d : delay l*l^2 = delay l*offset l + Real.pi := by
    rw [← sub_eq_iff_eq_add',← mul_sub,delay,div_mul_cancel₀ _ (drift_pos h).ne']
  rw [d,phase_add,show phase Real.pi = -1 from Complex.exp_pi_mul_I,mul_neg_one]

theorem intensity_limit : Tendsto intensity (𝓝 0) (𝓝 1) := by
  have t := ((tendsto_const_nhds (x:=(1:ℝ))).add
    ((tendsto_const_nhds (x:=(1:ℝ))).div Flag.gap_at_zero one_ne_zero)).div_const 2
  norm_num at t; unfold intensity; simpa only [one_div] using t

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Fin 3) ℂ H)

@[expose] noncomputable def loss (l t : ℝ) :=
  ‖correlation (lineProj b 0) (probe b) (middle b (l^2)) t - correlation (initial b l) (probe b) (cost b l) t‖

theorem probe_unit : ‖probe b‖ = 1 := by
  have u : star (probe b) * probe b = keep b := by
    rw [(probe_kept b).1,probe,add_mul,mul_add,mul_add,arrow_zero b 0 1 0 1 (by decide),
      arrow_zero b 1 0 1 0 (by decide),arrow_mul,arrow_mul,zero_add,add_zero,keep,Memory.cell,Memory.cell]
  have nz : keep b ≠ 0 := by
    intro h; have t := (keep_test b).1; rw [h,zero_mul] at t
    have n : ‖test b‖ = 1 := Flag.arrow_unit b 0 1; rw [← t,norm_zero] at n; exact zero_ne_one n
  have p := CStarRing.norm_star_mul_self (x:=keep b)
  have q : keep b * keep b = keep b := by
    rw [complement,sub_mul,one_mul,mul_sub,mul_one,(line_resolution b).proj,sub_self,sub_zero]
  rw [show star (keep b) = keep b by simp only [keep,star_add,(line_resolution b).adj],q] at p
  have o : ‖keep b‖ = 1 := mul_left_cancel₀ (norm_ne_zero_iff.mpr nz) (p.symm.trans (mul_one _).symm)
  have v := CStarRing.norm_star_mul_self (x:=probe b)
  rw [u,o] at v; nlinarith only [norm_nonneg (probe b),v]

theorem phase_loss {l : ℝ} (h : l ≠ 0) : loss b l (delay l) = 1 + intensity l := by
  have i : 0 < intensity l := by have p := Flag.gap_pos l; unfold intensity; positivity
  rw [loss,clipped_time,full_time,opposite h]
  have e (z : ℂ) : -z-(intensity l:ℂ)*z = -((↑(1+intensity l : ℝ) : ℂ)*z) := by push_cast; ring
  rw [e,norm_neg,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]

theorem phase_loss_limit : Tendsto (fun l => loss b l (delay l)) (𝓝[≠] 0) (𝓝 2) := by
  have p := (intensity_limit.const_add 1).mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  norm_num at p; apply p.congr'; filter_upwards [self_mem_nhdsWithin] with l h
  exact (phase_loss b (show l ≠ 0 from h)).symm

#print axioms drift
#print axioms fourth_order
#print axioms probe_unit
#print axioms phase_loss
#print axioms phase_loss_limit
end Triad
end RTwo
