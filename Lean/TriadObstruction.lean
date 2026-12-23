module

public import TriadGauge
public import FlagComparison

public section
namespace RTwo
namespace Triad
open ROne Symm Relay Memory NormedSpace Thermal Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Fin 3) ℂ H)
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

@[expose] noncomputable def gaugeError (l : ℝ) :=
  let Y := projector (diagH b l) (Set.Icc 0 (1/2))
  let U := gauge b l
  let O := test b
  ‖Y * (O - star U * (keep b * O * keep b) * U) * Y‖

theorem unchanged {l : ℝ} (hl : 0 ≤ l) (hs : l ≤ 1/2) :
    let U := gauge b l
    let K := diagH b l
    let P := keep b
    Ground K 0 ∧ U ∈ unitary (Op H) ∧
    (∀ S, Commute S (lineProj b 2) → Commute S (lineProj b 1) → Commute S U) ∧
    (∀ x, form (star U*lineProj b 2*U) x ≤ form K x) ∧
    (1-P)*U*calcReal K (inWindow 1) = 0 ∧ U*K*star U = K ∧
    ∀ β, restricted (U*K*star U) P β = restricted K P β := by
  have u := gauge_unit b l
  obtain ⟨a,c,d⟩ := gauge_comm b l
  have e : gauge b l * diagH b l * star (gauge b l) = diagH b l := by rw [← d.eq,mul_assoc,u.2,mul_one]
  refine ⟨diag_ground b hl,u,fun _ _ k => gauge_sym b l k,?_,?_,e,by intro β; rw [e]⟩
  · intro x
    rw [mul_assoc,a.eq,← mul_assoc,u.1,one_mul,diagH]
    have f : form (lineProj b 2 + l • lineProj b 1) x = form (lineProj b 2) x + l * form (lineProj b 1) x := by
      change inner ℝ x (lineProj b 2 x + l • lineProj b 1 x) = _
      rw [inner_add_right,real_inner_smul_right]; rfl
    have sp := line_resolution b
    rw [f,projection_form (sp.adj 1) (sp.proj 1)]
    exact le_add_of_nonneg_right (mul_nonneg hl (sq_nonneg _))
  · rw [(diag_window b hl hs).2,mul_assoc,← c.eq,← mul_assoc,complement,sub_sub_cancel,mul_sub,mul_one,
      (line_resolution b).proj,sub_self,zero_mul]

theorem gauge_error {l : ℝ} (hl : 0 ≤ l) (hs : l ≤ 1/2) :
    ‖test b‖ = 1 ∧ Commute (keep b) (test b) ∧ gaugeError b l = ‖1-phase l‖ := by
  obtain ⟨p,q⟩ := keep_test b
  have norm : ‖test b‖ = 1 := RTwo.Flag.arrow_unit b 0 1
  obtain ⟨x,y⟩ := gauge_test b l
  have r : star (gauge b l) * test b = test b := by
    exact (congrArg (star (gauge b l) * ·) x.symm).trans (by rw [← mul_assoc,(gauge_unit b l).1,one_mul])
  refine ⟨norm,p.trans q.symm,?_⟩
  dsimp only [gaugeError]
  rw [(diag_window b hl hs).1,p,q,r,y,mul_sub,mul_smul_comm,p,sub_mul,smul_mul_assoc,q,
    ← one_smul ℂ (test b),smul_smul,mul_one,← sub_smul,norm_smul,norm,mul_one]

theorem phase_slope : Tendsto (fun l => ‖1-phase l‖/l) (𝓝[>] 0) (𝓝 1) := by
  have t : Tendsto (fun l : ℝ => l/2) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr; constructor
    · have h : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using h.div_const 2
    · filter_upwards [self_mem_nhdsWithin] with l hl
      change 0 < l at hl; exact (show 0 < l/2 by positivity).ne'
  have a := (Real.tendsto_sin_div_nhdsNE_zero.comp t).abs
  rw [abs_one] at a; apply a.congr'; filter_upwards [self_mem_nhdsWithin] with l hl
  change 0 < l at hl
  rw [norm_sub_rev,phase,mul_comm (l:ℂ),Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul]
  simp only [Function.comp_def,abs_div,abs_of_pos hl,abs_of_pos (by norm_num : (0:ℝ) < 2)]; ring

/-- Exact linear response loss for a spectrally harmless wrong gauge. -/
theorem gauge_slope : Tendsto (fun l => gaugeError b l/l) (𝓝[>] 0) (𝓝 1) := by
  apply phase_slope.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with l h k
  rw [(gauge_error b (show 0 < l from h).le (show l < 1/2 from k).le).2.2]

#print axioms unchanged
#print axioms gauge_error
#print axioms gauge_slope
end Triad
end RTwo
