module

public import FiniteFunctional

public section
namespace RTwo
open ROne
variable {I J K H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H]
  {A V : H →L[ℂ] H} (adj : star A = A)

@[expose] noncomputable def minEnergy : ℝ := (centered_coordinates A adj).choose
@[expose] noncomputable def modes : BasisData (Fin (Module.finrank ℂ H)) (H →L[ℂ] H) :=
  (centered_coordinates A adj).choose_spec.choose
@[expose] noncomputable def modeLines := (centered_coordinates A adj).choose_spec.choose_spec.choose

theorem mode_spec : Ground A (minEnergy adj) ∧ Resolution (modeLines adj) ∧
    Aligned (modes adj) (modeLines adj) ∧ (∀ k, modeLines adj k ≠ 0) ∧
    (∃ k, (modes adj).E k = 0) ∧ spectral (modeLines adj) (modes adj).E = shifted A (-(minEnergy adj)) :=
  (centered_coordinates A adj).choose_spec.choose_spec.choose_spec

@[expose] noncomputable def energyFilter (ν : I → ℝ) (χ : ℝ → ℝ) (w : ℝ) := (modes adj).band ν χ w

omit [FiniteDimensional ℂ H] [Nontrivial H] [CompleteSpace H] in
theorem shift_bracket (A X : H →L[ℂ] H) (t : ℝ) : bracket (shifted A t) X = bracket A X := by
  rw [shifted,bracket,bracket,add_mul,mul_add,smul_mul_assoc,one_mul,mul_smul_comm,mul_one]; abel

variable (ν : I → ℝ) (χ : ℝ → ℝ) (w : ℝ)

/-- The filter on a single transition depends only on the energy difference;
in particular subtracting the ground energy has no effect. -/
theorem transfer_action (X : I → (H →L[ℂ] H)) (i : I) {t : ℝ} (eq : bracket A (X i) = t • X i) :
    energyFilter adj ν χ w X i = χ ((t+ν i)/w) • X i := by
  obtain ⟨_,sp,al,_,_,me⟩ := mode_spec adj
  let p := modes adj
  let P := modeLines adj
  have h : mismatch (spectral P p.E) (fun _ => (0:ℝ)) X i = t • X i := by
    rw [mismatch,zero_smul,add_zero,me]; exact (shift_bracket A (X i) _).trans eq
  apply block_ext sp; intro k l
  rw [energyFilter,filter_block al,mul_smul_comm,smul_mul_assoc]
  by_cases hz : P k * X i * P l = 0
  · rw [hz,smul_zero,smul_zero]
  have hh := mismatch_block sp p.E (fun _ => 0) X i k l
  rw [h,mul_smul_comm,smul_mul_assoc,add_zero] at hh
  have he := smul_left_injective ℝ hz hh
  rw [he]

variable [Fintype K] {P : K → (H →L[ℂ] H)} {e : K → ℝ}

omit [FiniteDimensional ℂ H] [Nontrivial H] in
theorem transition (sp : Resolution P) (e : K → ℝ) (X : H →L[ℂ] H) (k l : K) :
    bracket (spectral P e) (P k * X * P l) = (e k-e l) • (P k * X * P l) := by
  rw [bracket,← mul_assoc,← mul_assoc,spectral_col sp,smul_mul_assoc,smul_mul_assoc,
    mul_assoc _ (P l),spectral_row sp,mul_smul_comm,sub_smul]

/-- A finite sum formula valid for any resolution, not only simple lines. -/
theorem transition_sum (sp : Resolution P) (eq : spectral P e = A)
    (X : I → (H →L[ℂ] H)) (i : I) : energyFilter adj ν χ w X i =
      ∑ k, ∑ l, χ ((e k-e l+ν i)/w) • (P k*X i*P l) := by
  let Y (k l : K) (j : I) := P k * X j * P l
  have dec : (∑ k, ∑ l, Y k l) = X := by
    funext j; simp only [Finset.sum_apply,Y,← Finset.mul_sum,sp.full,mul_one,← Finset.sum_mul,one_mul]
  conv_lhs => rw [← dec,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl; intro k _
  rw [map_sum,Finset.sum_apply]; apply Finset.sum_congr rfl; intro l _
  apply transfer_action; rw [← eq]; exact transition sp e (X i) k l

omit [FiniteDimensional ℂ H] [Nontrivial H] [Fintype K] in
theorem rotated_self (adj : star A = A) (V : H →L[ℂ] H) : star (V*A*star V) = V*A*star V := by
  rw [star_mul,star_mul,star_star,adj,← mul_assoc]

omit [FiniteDimensional ℂ H] [Nontrivial H] [Fintype K] in
theorem rotate_back (hv : star V * V = 1) (A : H →L[ℂ] H) : star V * (V*A*star V) * V = A := by
  rw [← mul_assoc,← mul_assoc,hv,one_mul,mul_assoc,hv,mul_one]

omit [Fintype K] in
theorem ground_invariant (hv : star V * V = 1) (hv' : V * star V = 1) :
    minEnergy (rotated_self adj V) = minEnergy adj := by
  have h := (mode_spec (rotated_self adj V)).1.rotate hv hv'
  rw [rotate_back hv] at h
  exact h.unique (mode_spec adj).1

#print axioms mode_spec
#print axioms transfer_action
#print axioms transition_sum
#print axioms ground_invariant
end RTwo
