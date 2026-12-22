module

public import FullPath
public import Mathlib.Analysis.InnerProductSpace.Spectrum

public section
namespace RTwo
open ROne
variable {K H : Type*} [Fintype K] [DecidableEq K] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]

@[expose] noncomputable def forgetNorm (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] :
    (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →ₗ[ℂ] H) :=
  { (LinearMap.toContinuousLinearMap (𝕜:=ℂ) (E:=H) (F':=H)).symm with
    map_mul' := by intro X Y; rfl
    map_star' := by
      intro X
      change (star X).toLinearMap = star X.toLinearMap
      rw [ContinuousLinearMap.star_eq_adjoint,LinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_toLinearMap] }

@[expose] noncomputable def coord (b : OrthonormalBasis K ℂ H) :
    (H →L[ℂ] H) ≃⋆ₐ[ℂ] Matrix K K ℂ := (forgetNorm H).trans (LinearMap.toMatrixOrthonormal b)

variable (b : OrthonormalBasis K ℂ H)

@[expose] noncomputable def lineProj (k : K) : H →L[ℂ] H :=
  (coord b).symm (Matrix.diagonal fun l => if l = k then 1 else 0)

@[expose] noncomputable def readBasis (f : K → ℝ) (pos : ∀ k, 0 ≤ f k) : BasisData K (H →L[ℂ] H) :=
  ⟨(coord b).toAlgEquiv.toRingEquiv,f,pos⟩

theorem coord_scalar (t : ℝ) (X : H →L[ℂ] H) : coord b (t • X) = (t:ℂ) • coord b X := by
  rw [← Complex.coe_smul t X,map_smul]

theorem coord_line (k : K) : coord b (lineProj b k) =
    Matrix.diagonal (fun l => if l = k then 1 else 0) := (coord b).apply_symm_apply _

theorem coord_aligned (f : K → ℝ) (pos : ∀ k, 0 ≤ f k) :
    Aligned (readBasis b f pos) (lineProj b) := ⟨coord_scalar b,coord_line b⟩

theorem coord_spectral (f : K → ℝ) : coord b (spectral (lineProj b) f) =
    Matrix.diagonal (fun i => (f i : ℂ)) := by
  change coord b (∑ k, f k • lineProj b k) = _
  rw [map_sum]; apply Matrix.ext; intro i j
  rw [Matrix.sum_apply,Finset.sum_eq_single i]
  · rw [coord_scalar,coord_line,Matrix.smul_apply,Matrix.diagonal_apply,Matrix.diagonal_apply]
    by_cases e : i = j <;> simp [e]
  · intro k _ ne; rw [coord_scalar,coord_line,Matrix.smul_apply,Matrix.diagonal_apply]
    simp [Ne.symm ne]
  · simp

theorem line_resolution : Resolution (lineProj b) := by
  have inj : Function.Injective (coord b) := (coord b).injective
  constructor
  · have h := coord_spectral b (fun _ => 1)
    change coord b (∑ k, (1:ℝ) • lineProj b k) = _ at h
    apply inj; simpa using h
  · intro k; apply inj
    rw [map_star,coord_line,Matrix.star_eq_conjTranspose]
    apply Matrix.ext; intro i j
    rw [Matrix.conjTranspose_apply,Matrix.diagonal_apply,Matrix.diagonal_apply]
    by_cases h : i = j
    · subst j; by_cases h' : i = k <;> simp [h']
    · simp [h,Ne.symm h]
  · intro k; apply inj
    rw [map_mul,coord_line,Matrix.diagonal_mul_diagonal,Matrix.diagonal_eq_diagonal_iff]
    intro i; split <;> simp
  · intro k l h; apply inj
    rw [map_mul,coord_line,coord_line,map_zero,Matrix.diagonal_mul_diagonal]
    apply Matrix.ext; intro i j; rw [Matrix.diagonal_apply,Matrix.zero_apply]
    by_cases hik : i = k
    · subst i; simp [h]
    · simp [hik]

theorem line_ne_zero (k : K) : lineProj b k ≠ 0 := by
  intro h; have z := coord_line b k
  rw [h,map_zero] at z
  have q := congrArg (fun M : Matrix K K ℂ => M k k) z; simp at q

#print axioms coord_aligned
#print axioms coord_spectral
#print axioms line_resolution
end RTwo
