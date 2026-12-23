module

public import TraceStates

public section
namespace RTwo
namespace Stats
open Symm ROne
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [Fintype I] [DecidableEq I] {X Y ρ E : Op H} {C : ℝ}

@[expose] noncomputable def tests (X : Op H) : Op H →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (tracePair X)
/-- Dual of operator norm under the ordinary, unnormalized trace.
The self-adjoint case below is identified with the sum of absolute eigenvalues. -/
@[expose] noncomputable def traceNorm (X : Op H) := ‖tests X‖

omit [CompleteSpace H] in
theorem norm_nn (X : Op H) : 0 ≤ traceNorm X := norm_nonneg (tests X)

omit [CompleteSpace H] in
theorem trace_test (X Y : Op H) : ‖tr (X*Y)‖ ≤ traceNorm X * ‖Y‖ := (tests X).le_opNorm Y

omit [CompleteSpace H] in
theorem test_unit (X : Op H) (c : ‖Y‖ ≤ 1) : ‖tr (X*Y)‖ ≤ traceNorm X :=
  (trace_test X Y).trans (mul_le_of_le_one_right (norm_nn _) c)

omit [CompleteSpace H] in
theorem testing (hc : 0 ≤ C) (bound : ∀ Y : Op H, ‖Y‖ ≤ 1 → ‖tr (X*Y)‖ ≤ C) : traceNorm X ≤ C :=
  ContinuousLinearMap.opNorm_le_of_unit_norm hc (fun Y h => bound Y h.le)

@[expose] noncomputable def bit (x : ℝ) := if 0 ≤ x then (1:ℝ) else -1

theorem bit_mul (x : ℝ) : x * bit x = |x| := by
  unfold bit; split
  · next h => rw [abs_of_nonneg h,mul_one]
  · next h => rw [abs_of_neg (lt_of_not_ge h),mul_neg_one]

omit [FiniteDimensional ℂ H] [DecidableEq I] in
theorem bit_contract {p : I → Op H} (sp : Resolution p) (f : I → ℝ) : ‖spectral p (bit ∘ f)‖ ≤ 1 := by
  apply complementary_norm (Y:=0)
  rw [sp.self,sp.multiply,mul_zero,add_zero,← sp.unital]
  congr 1; funext i; simp only [Function.comp_apply,bit]; split <;> norm_num

theorem basis_test (b : OrthonormalBasis I ℂ H) (e : I → ℝ) (Y : Op H) :
    ‖tr (spectral (lineProj b) e * Y)‖ ≤ (∑ i, |e i|)*‖Y‖ := by
  rw [tr_pair,Finset.sum_mul]
  apply (norm_sum_le _ _).trans; apply Finset.sum_le_sum; intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (norm_inner_le_norm _ _).trans
  rw [b.norm_eq_one,one_mul]; simpa using Y.le_opNorm (b i)

set_option maxHeartbeats 600000 in
theorem norm_diag (b : OrthonormalBasis I ℂ H) (e : I → ℝ) :
    traceNorm (spectral (lineProj b) e) = ∑ i, |e i| := by
  have nn : 0 ≤ ∑ i, |e i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  apply le_antisymm
  · exact (tests (spectral (lineProj b) e)).opNorm_le_bound nn (fun Y => basis_test b e Y)
  have h := test_unit (spectral (lineProj b) e) (bit_contract (line_resolution b) e)
  rw [(line_resolution b).multiply,tr_diag] at h
  simpa only [Function.comp_apply,bit_mul,Complex.norm_real,Real.norm_of_nonneg nn] using h

theorem norm_positive (h : positive ρ) : traceNorm ρ = (tr ρ).re := by
  obtain ⟨b,e,rfl⟩ := finite_resolution _ h.1
  have he := nonneg_levels b e h.effect
  rw [norm_diag,tr_diag,Complex.ofReal_re]
  exact Finset.sum_congr rfl (fun i _ => abs_of_nonneg (he i))

theorem density.test (h : density ρ) (X : Op H) : ‖tr (ρ*X)‖ ≤ ‖X‖ := by
  have n := trace_test ρ X
  rwa [norm_positive h.1,h.2,Complex.one_re,one_mul] at n

theorem density.support_test (h : density ρ) (left : E*ρ = ρ) (he : star E = E) (X : Op H) :
    ‖tr (ρ*X)‖ ≤ ‖E*X*E‖ := (congrArg norm (h.low_test left he X)).le.trans (h.test _)

#print axioms testing
#print axioms norm_diag
#print axioms density.support_test
end Stats
end RTwo
