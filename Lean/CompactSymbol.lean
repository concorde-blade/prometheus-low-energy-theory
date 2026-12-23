module

public import GridMoment

public section
namespace RTwo
namespace PulseGrid
open Filter Topology

/-- This filter is fixed once, not selected for each frequency or each volume. -/
@[expose] noncomputable def along : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

instance along_nonempty : along.NeBot := by unfold along; infer_instance

theorem along_top : along ≤ atTop := Ultrafilter.of_le _

theorem compact_value (x : ℝ) : ∃ y ∈ Set.Icc (-1:ℝ) 1,
    Tendsto (fun n => ((mesh n).symbol x).re) along (𝓝 y) := by
  let f (n : ℕ) := ((mesh n).symbol x).re
  have hf : ∀ᶠ n in along, f n ∈ Set.Icc (-1:ℝ) 1 := by
    apply along_top; filter_upwards [eventually_gt_atTop 0] with n hn
    exact abs_le.mp ((Complex.abs_re_le_norm _).trans (symbol_norm hn x))
  have h : (↑((Ultrafilter.of (atTop : Filter ℕ)).map f) : Filter ℝ) ≤ 𝓟 (Set.Icc (-1:ℝ) 1) := by
    rw [Ultrafilter.coe_map,le_principal_iff]; exact hf
  obtain ⟨y,mem,hy⟩ := isCompact_Icc.ultrafilter_le_nhds _ h
  rw [Ultrafilter.coe_map] at hy
  exact ⟨y,mem,hy⟩

@[expose] noncomputable def window (x : ℝ) := (compact_value x).choose

theorem window_bound (x : ℝ) : |window x| ≤ 1 := abs_le.mpr (compact_value x).choose_spec.1

theorem pointwise (x : ℝ) : Tendsto (fun n => (mesh n).symbol x) along (𝓝 (window x:ℂ)) := by
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp (compact_value x).choose_spec.2
  simpa only [Function.comp_def,symbol_real,window] using h

theorem normalized : window 0 = 1 := by
  have e : Tendsto (fun n => (mesh n).symbol 0) along (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    apply along_top; filter_upwards [eventually_gt_atTop 0] with n hn
    exact (symbol_origin hn).symm
  exact_mod_cast tendsto_nhds_unique (pointwise 0) e

theorem symmetric (x : ℝ) : window (-x) = window x := by
  apply Complex.ofReal_inj.mp
  exact tendsto_nhds_unique (pointwise (-x)) (by simpa only [symbol_even] using pointwise x)

theorem supported {x : ℝ} (h : 3/8 ≤ |x|) : window x = 0 := by
  exact_mod_cast tendsto_nhds_unique (pointwise x) ((strict_limit h).mono_left along_top)

theorem moment : ∀ᶠ n in along, (mesh n).charge pulseRate ≤ timeBudget := by
  apply along_top; filter_upwards [eventually_gt_atTop 0] with n hn; exact mesh_charge hn

#print axioms compact_value
#print axioms pointwise
#print axioms normalized
#print axioms supported
#print axioms moment
end PulseGrid
end RTwo
