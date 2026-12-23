module

public import HeatFilter

public section
namespace RTwo
namespace Thermal
open ROne Symm Stats
variable {H I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [Nontrivial H] {K : Op H} {β w c : ℝ}

/-- Re-solve the spectral coordinates in any orthogonal resolution,
so the auxiliary centered basis does not determine the thermal trace. -/
theorem filter_cell [Fintype J] {P : J → Op H} {e : J → ℝ} (sp : Resolution P) (eq : spectral P e = K)
    (hk : star K = K) (ν : I → ℝ) (χ : ℝ → ℝ) (w : ℝ) (C : I → Op H) (i : I) (j k : J) :
    P j * energyFilter hk ν χ w C i * P k = χ ((e j-e k+ν i)/w) • (P j*C i*P k) := by
  rw [transition_sum hk ν χ w sp eq,Finset.mul_sum,Finset.sum_eq_single j]
  · rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_eq_single k]
    · rw [mul_smul_comm,smul_mul_assoc,← mul_assoc,← mul_assoc,sp.proj,mul_assoc _ (P k),sp.proj]
    · intro l _ ne
      rw [mul_assoc (P j),smul_mul_assoc,mul_assoc _ (P l),sp.orth l k ne,mul_zero,smul_zero,mul_zero]
    · simp
  · intro l _ ne
    rw [Finset.mul_sum]; apply Finset.sum_eq_zero; intro m _
    rw [mul_smul_comm,← mul_assoc,← mul_assoc,sp.orth j l ne.symm,zero_mul,zero_mul,smul_zero]
  · simp

theorem filter_activated (hk : star K = K) (ν : I → ℝ) {χ : ℝ → ℝ}
    (hw : 0 < w) (hf : ∀ t, c < t → χ t = 0) (hb : 0 ≤ β) (C : I → Op H) (i : I) :
    traceNorm (energyFilter hk ν χ w C i*gibbs K β) ≤ weight β (ν i-c*w) * ‖energyFilter hk ν χ w C i‖ := by
  obtain ⟨b,e,eq⟩ := finite_resolution _ hk
  have down (j k) (ne : lineProj b j*energyFilter hk ν χ w C i*lineProj b k ≠ 0) :
      e j + (ν i-c*w) ≤ e k := by
    by_contra! er
    have h : c < (e j-e k+ν i)/w := (lt_div_iff₀ hw).mpr (by linarith only [er])
    rw [filter_cell (line_resolution b) eq,hf _ h,zero_smul] at ne
    exact ne rfl
  have z := activated b hb down
  rwa [eq] at z

/-- Exact activation at the actual narrow support, with the cost of
that row, not the minimum cost over sites. -/
theorem narrow_activated (hk : star K = K) (ν : I → ℝ) (hw : 0 < w) (hb : 0 ≤ β)
    (C : I → Op H) (i : I) :
    traceNorm (energyFilter hk ν PulseGrid.window w C i*gibbs K β) ≤
      Real.exp (β*(3/8*w)) * (weight β (ν i)*‖C i‖) := by
  have z := filter_activated (χ:=PulseGrid.window) (c:=3/8) hk ν hw
    (fun t h => PulseGrid.supported (h.le.trans (le_abs_self _))) hb C i
  apply z.trans
  rw [sub_eq_add_neg,weight_add,mul_comm (weight β (ν i)),mul_assoc]
  have eq : weight β (-(3/8*w)) = Real.exp (β*(3/8*w)) := by rw [weight,neg_mul_neg]
  rw [eq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (filter_bound hk ν w C i) (weight_pos _ _).le)
    (Real.exp_pos _).le

#print axioms filter_cell
#print axioms filter_activated
#print axioms narrow_activated
end Thermal
end RTwo
