module

public import HeatRows

public section
namespace RTwo
namespace Thermal
open ROne Symm Stats PulseGrid NormedSpace Filter Topology
variable {H I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [Nontrivial H] {K ρ : Op H} {β w : ℝ}

/-- A positive, mass-one time grid gives norm one, including for a
right-weighted trace ideal. The grid is the actual strict filter grid. -/
theorem time_mass {n : ℕ} (hn : 0 < n) : (∑ j ∈ (mesh n).nodes, ‖(mesh n).coeff j‖) = 1 := by
  have p := PulseGrid.mass_pos hn
  simp only [mesh,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (pulse_nonneg _ _) p.le)]
  rw [Finset.sum_product]
  simp only [← Finset.sum_div]
  exact div_self p.ne'

omit [FiniteDimensional ℂ H] in
theorem mesh_bound {n : ℕ} (hn : 0 < n) (hk : star K = K) (ν w : ℝ) (X : Op H) :
    ‖(mesh n).applyAt ν w (fun t => heis K t X)‖ ≤ ‖X‖ := by
  unfold TimeMesh.applyAt
  apply (norm_sum_le _ _).trans
  conv_rhs => rw [← one_mul ‖X‖,← time_mass hn,Finset.sum_mul]
  apply Finset.sum_le_sum; intro j _
  rw [norm_smul,norm_smul,phase_norm,one_mul]
  exact mul_le_mul_of_nonneg_left (evolve_norm (clock_skew hk) _ X) (norm_nonneg _)

theorem filter_bound (hk : star K = K) (ν : I → ℝ) (w : ℝ) (C : I → Op H) (i : I) :
    ‖energyFilter hk ν window w C i‖ ≤ ‖C i‖ := by
  apply le_of_tendsto (TimeMesh.mesh_filter PulseGrid.pointwise hk ν w C i).norm
  apply along_top; filter_upwards [eventually_gt_atTop 0] with n hn
  exact mesh_bound hn hk _ _ _

omit [Nontrivial H] in
theorem heis_trace (hk : star K = K) (c : Commute K ρ) (t : ℝ) (X : Op H) :
    traceNorm (heis K t X * ρ) = traceNorm (X*ρ) := by
  have e : Commute (exp (t • clock K)) ρ := ((c.smul_left (-Complex.I)).smul_left t).exp_left
  have sk := clock_skew hk
  rw [heis,evolve,mul_assoc,e.eq,← mul_assoc,mul_assoc _ X ρ]
  exact norm_unitaries (unit_time (B:=-clock K) (by rw [star_neg,sk]) t) (unit_time sk t) _

omit [Nontrivial H] in
theorem mesh_trace {n : ℕ} (hn : 0 < n) (hk : star K = K) (c : Commute K ρ) (ν w : ℝ) (X : Op H) :
    traceNorm ((mesh n).applyAt ν w (fun t => heis K t X)*ρ) ≤ traceNorm (X*ρ) := by
  rw [TimeMesh.applyAt,Finset.sum_mul]
  apply (Stats.norm_sum _ _).trans
  conv_rhs => rw [← one_mul (traceNorm _),← time_mass hn,Finset.sum_mul]
  apply Finset.sum_le_sum; intro j _
  rw [smul_mul_assoc,smul_mul_assoc,norm_scalar,norm_scalar,phase_norm,one_mul,heis_trace hk c]

theorem filter_trace (hk : star K = K) (c : Commute K ρ) (ν : I → ℝ) (w : ℝ) (C : I → Op H) (i : I) :
    traceNorm (energyFilter hk ν window w C i * ρ) ≤ traceNorm (C i*ρ) := by
  have t := (TimeMesh.mesh_filter PulseGrid.pointwise hk ν w C i).mul_const ρ
  apply le_of_tendsto (Stats.norm_continuous.continuousAt.tendsto.comp t)
  apply along_top; filter_upwards [eventually_gt_atTop 0] with n hn
  exact mesh_trace hn hk c _ _ _

#print axioms time_mass
#print axioms filter_bound
#print axioms filter_trace
end Thermal
end RTwo
