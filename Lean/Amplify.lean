module

public import SpinSpectra

public section
namespace RTwo
namespace Amp
open Symm NormedSpace
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (φ : Op H →⋆ₐ[ℂ] Op F)

@[expose] noncomputable def asCLM := LinearMap.toContinuousLinearMap φ.toAlgHom.toLinearMap

theorem continuous : Continuous φ := (asCLM φ).continuous

/-- The finite-dimensional continuity constant is not a physical
constant. C* applied twice eliminates it even at large multiplicity. -/
theorem contraction (X : Op H) : ‖φ X‖ ≤ ‖X‖ := by
  let M := ‖asCLM φ‖
  have p : 0 ≤ M := norm_nonneg (asCLM φ)
  have small : M ≤ Real.sqrt M := by
    apply (asCLM φ).opNorm_le_bound (Real.sqrt_nonneg _); intro Y
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    change ‖φ Y‖ ^ 2 ≤ _
    rw [mul_pow,Real.sq_sqrt p,sq,sq,← CStarRing.norm_star_mul_self,← CStarRing.norm_star_mul_self,
      ← map_star,← map_mul]
    exact (asCLM φ).le_opNorm (star Y * Y)
  have sqb : M^2 ≤ M := (pow_le_pow_left₀ p small 2).trans_eq (Real.sq_sqrt p)
  exact ((asCLM φ).le_opNorm X).trans (mul_le_of_le_one_left (norm_nonneg _) (show M ≤ 1 by nlinarith only [sqb]))

theorem exponential (X : Op H) : φ (exp X) = exp (φ X) := by
  let +nondep : NormedAlgebra ℚ (Op H) := .restrictScalars ℚ ℝ (Op H)
  let +nondep : NormedAlgebra ℚ (Op F) := .restrictScalars ℚ ℝ (Op F)
  exact map_exp φ (continuous φ) X

omit [FiniteDimensional ℂ H] in
theorem real_smul (x : ℝ) (A : Op H) : φ (x • A) = x • φ A := by
  rw [← Complex.coe_smul x A,map_smul,Complex.coe_smul]

omit [FiniteDimensional ℂ H] in
theorem unit {X : Op H} (u : X ∈ unitary (Op H)) : φ X ∈ unitary (Op F) :=
  ⟨by rw [← map_star,← map_mul,u.1,map_one],by rw [← map_star,← map_mul,u.2,map_one]⟩

omit [FiniteDimensional ℂ H] in
theorem comm {X Y : Op H} (c : Commute X Y) : Commute (φ X) (φ Y) := by
  change φ X * φ Y = φ Y * φ X; rw [← map_mul,c.eq,map_mul]

variable {I : Type*} [Fintype I] {P : I → Op H}

omit [FiniteDimensional ℂ H] in
theorem resolution (sp : Resolution P) : Resolution (fun i => φ (P i)) := by
  constructor
  · rw [← map_sum,sp.full,map_one]
  · intro i; rw [← map_star,sp.adj]
  · intro i; rw [← map_mul,sp.proj]
  · intro i j h; rw [← map_mul,sp.orth i j h,map_zero]

omit [FiniteDimensional ℂ H] in
theorem diagonal (P : I → Op H) (e : I → ℝ) :
    φ (spectral P e) = spectral (fun i => φ (P i)) e := by
  change φ (∑ i, e i • P i) = ∑ i, e i • φ (P i)
  simp only [map_sum,real_smul]

variable [FiniteDimensional ℂ F] {K U p : Op H} {a : ℝ}

theorem calc_real (hk : star K = K) (f : ℝ → ℝ) :
    φ (calcReal K f) = calcReal (φ K) f := by
  obtain ⟨b,e,rfl⟩ := finite_resolution K hk
  rw [real_of_resolution (line_resolution b),diagonal,diagonal,real_of_resolution (resolution φ (line_resolution b))]

theorem inclusion (hk : star K = K) (kill : (1-p)*U*calcReal K (inWindow a) = 0) :
    (1-φ p)*φ U*calcReal (φ K) (inWindow a) = 0 := by
  rw [← calc_real φ hk,← map_one φ,← map_sub,← map_mul,← map_mul,kill,map_zero]

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ H] in
theorem corner (K p U : Op H) (a : ℝ) :
    φ (Response.reduced K p U a) = Response.reduced (φ K) (φ p) (φ U) a := by
  simp only [Response.reduced,padded,map_mul,map_add,map_sub,map_one,map_star,real_smul]

#print axioms contraction
#print axioms exponential
#print axioms calc_real
#print axioms inclusion
end Amp
end RTwo
