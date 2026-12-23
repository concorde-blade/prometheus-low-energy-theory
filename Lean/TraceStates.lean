module

public import FiniteTrace

public section
namespace RTwo
namespace Stats
open Symm ROne
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [Fintype I] [DecidableEq I] {X Y ρ E : Op H}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- No strict positivity, commutation or simplicity of the eigenvalues. -/
@[expose] def positive (X : Op H) : Prop := star X = X ∧ ∀ x, 0 ≤ form X x
@[expose] def density (ρ : Op H) : Prop := positive ρ ∧ tr ρ = 1

omit [DecidableEq I] in
theorem tr_re (b : OrthonormalBasis I ℂ H) (X : Op H) : (tr X).re = ∑ i, form X (b i) := by
  classical
  rw [tr_coord b,Matrix.trace,Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Matrix.diag_apply,entry,form,real_inner_eq_re_inner ℂ]; rfl

omit [FiniteDimensional ℂ H] in
theorem positive.sandwich (h : positive ρ) (X : Op H) : positive (X*ρ*star X) := by
  refine ⟨by rw [star_mul,star_mul,star_star,h.1,mul_assoc],fun x => ?_⟩
  have z := dress_form ρ (star X) x
  rw [star_star] at z; rw [z]; exact h.2 _

theorem positive.tr_nn (h : positive ρ) : 0 ≤ (tr ρ).re := by
  rw [tr_re (stdOrthonormalBasis ℂ H)]; exact Finset.sum_nonneg (fun _ _ => h.2 _)

theorem positive.effect (h : positive ρ) (X : Op H) : 0 ≤ (tr (ρ * (star X*X))).re := by
  rw [← mul_assoc,cycle _ X,← mul_assoc]; exact (h.sandwich X).tr_nn

theorem nonneg_levels (b : OrthonormalBasis I ℂ H) (e : I → ℝ)
    (h : ∀ X, 0 ≤ (tr (spectral (lineProj b) e * (star X*X))).re) (i : I) : 0 ≤ e i := by
  have z := h (lineProj b i)
  have sp := line_resolution b
  rw [sp.adj,sp.proj,spectral_col sp,tr_real,tr_line,mul_one,Complex.ofReal_re] at z
  exact z

theorem diag_positive (b : OrthonormalBasis I ℂ H) (e : I → ℝ) (he : ∀ i, 0 ≤ e i) :
    positive (spectral (lineProj b) e) := by
  refine ⟨(line_resolution b).self e,fun x => ?_⟩
  rw [spectral_form (line_resolution b)]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (he i) (sq_nonneg _))

theorem from_effects (h : star ρ = ρ) (t : ∀ X, 0 ≤ (tr (ρ * (star X*X))).re) : positive ρ := by
  obtain ⟨b,e,rfl⟩ := finite_resolution _ h
  exact diag_positive b e (nonneg_levels b e t)

theorem density.decompose (h : density ρ) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H) (e : Fin (Module.finrank ℂ H) → ℝ),
      spectral (lineProj b) e = ρ ∧ (∀ i, 0 ≤ e i) ∧ ∑ i, e i = 1 := by
  obtain ⟨b,e,rfl⟩ := finite_resolution _ h.1.1
  refine ⟨b,e,rfl,nonneg_levels b e h.1.effect,?_⟩
  have r := h.2; rw [tr_diag] at r; exact_mod_cast r

omit [FiniteDimensional ℂ H] in
theorem density.push (h : density ρ) (keep : star X*X*ρ = ρ) : density (X*ρ*star X) := by
  refine ⟨h.1.sandwich X,?_⟩
  rw [cycle _ (star X),← mul_assoc,keep,h.2]

omit [FiniteDimensional ℂ H] in
theorem density.low_test (h : density ρ) (left : E*ρ = ρ) (he : star E = E) (X : Op H) :
    tr (ρ*X) = tr (ρ*(E*X*E)) := by
  have right := congrArg star left
  rw [star_mul,he,h.1.1] at right
  rw [← mul_assoc ρ,← mul_assoc ρ,right,cycle _ E,← mul_assoc,left]

#print axioms positive.effect
#print axioms from_effects
#print axioms density.decompose
#print axioms density.push
end Stats
end RTwo
