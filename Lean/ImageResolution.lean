module

public import ImageUnits

public section
namespace RTwo
namespace ImageUnits
open Spin ROne
variable {J H : Type*} [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

/-- Only diagonal units on distinct sites have to commute here. -/
@[expose] def Compatible := ∀ i j, i ≠ j → ∀ a b, Commute (proj (φ i) a) (proj (φ j) b)
@[expose] noncomputable def lines := Product.cell (fun i => proj (φ i))

variable (far : Compatible φ) (x₀ : Config D)

include far x₀ in
theorem lines_resolution : Resolution (lines φ) :=
  Product.joint _ (fun i => resolve (φ i)) far x₀

omit [DecidableEq J] in include far in
theorem diagonal_hit (j : J) (e : D j → ℝ) (x : Config D) :
    diag (φ j) e * lines φ x = e (x j) • lines φ x := by
  have hit : proj (φ j) (x j) * lines φ x = lines φ x :=
    Product.cell_hit _ (fun i => resolve (φ i)) far j x
  rw [diag_spectral,← hit,← mul_assoc,spectral_col (resolve (φ j)),smul_mul_assoc]

include far x₀ in
theorem diagonal_joint (j : J) (e : D j → ℝ) :
    spectral (lines φ) (fun x => e (x j)) = diag (φ j) e := by
  have res := lines_resolution φ far x₀
  apply block_ext res; intro i k
  rw [mul_assoc,mul_assoc,spectral_col res,diagonal_hit φ far]

include far x₀ in
theorem line_h (E : ∀ j, D j → ℝ) (j : J) : siteH (lines φ) (levels E) j = diag (φ j) (E j) :=
  diagonal_joint φ far x₀ j _

include far x₀ in
theorem line_q (E : ∀ j, D j → ℝ) (j : J) :
    Resolution.flags (lines φ) (levels E) j = diag (φ j) (fun u => flag (E j u)) :=
  diagonal_joint φ far x₀ j (fun u => flag (E j u))

variable {G : Geometry J (H →L[ℂ] H)} {B : Finset J → Subring (H →L[ℂ] H)}

omit [Fintype J] [DecidableEq J] in
theorem compatible_of_sites (regions : Regions G B) (inside : ∀ i M, φ i M ∈ B {i}) : Compatible φ := by
  intro i j ne a b
  exact regions.separated (inside i _) (inside j _) (by simp [ne])

#print axioms lines_resolution
#print axioms diagonal_joint
#print axioms line_h
#print axioms line_q
end ImageUnits
end RTwo
