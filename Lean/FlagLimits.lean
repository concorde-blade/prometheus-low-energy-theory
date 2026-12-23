module

public import FlagAngles

public section
namespace RTwo
namespace Flag
open Real Filter Topology

theorem small_angle : Tendsto (fun l => angle l/l) (𝓝[>] 0) (𝓝 2) := by
  have t : Tendsto (fun x : ℝ => arctan x/x) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_arctan 0))
  have s : Tendsto (fun l : ℝ => 2*l) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have y : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using y.const_mul 2
    · filter_upwards [self_mem_nhdsWithin] with l hl
      change 0 < l at hl; exact (show 0 < 2*l by positivity).ne'
  have b := (t.comp s).mul_const 2
  rw [one_mul] at b
  apply b.congr'; filter_upwards [self_mem_nhdsWithin] with l hl
  change 0 < l at hl; change arctan (2*l)/(2*l)*2 = arctan (2*l)/l
  field_simp

/-- No assumption that n is fixed. n must be positive for the normalized
ratio; that qualification is necessary at n=0. -/
theorem small_train {ι : Type*} {F : Filter ι} {l : ι → ℝ} {n : ι → ℕ}
    (pos : ∀ᶠ i in F, 0 < l i ∧ 0 < n i) (h : Tendsto (fun i => n i*l i) F (𝓝 0)) :
    Tendsto (fun i => pulse (l i) (n i) / ((n i:ℝ)^2*l i^2)) F (𝓝 4) := by
  have u : Tendsto l F (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,pos.mono fun _ h => h.1⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (pos.mono fun _ h => h.1.le) ?_
    filter_upwards [pos] with i hi
    exact le_mul_of_one_le_left hi.1.le (by exact_mod_cast hi.2)
  have r : Tendsto (fun i => angle (l i)/l i) F (𝓝 2) := small_angle.comp u
  have arg : Tendsto (fun i => n i * angle (l i)) F (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have y := h.mul r; rw [zero_mul] at y
      apply y.congr'; filter_upwards [pos] with i hi
      have := hi.1; field_simp
    · filter_upwards [pos] with i hi
      exact (mul_pos (Nat.cast_pos.mpr hi.2) (angle_pos hi.1)).ne'
  have p := (((Real.tendsto_sin_div_nhdsNE_zero.comp arg).mul r).pow 2)
  rw [show ((1:ℝ)*2)^2 = 4 by norm_num] at p
  apply p.congr'; filter_upwards [pos] with i hi
  have := angle_pos hi.1; have := hi.1; have := hi.2
  simp only [Function.comp_def,pulse]; field_simp

#print axioms small_train
end Flag
end RTwo
