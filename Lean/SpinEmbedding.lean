module

public import SpinPlacement

public section
namespace RTwo
namespace Spin
open ROne
variable {J H : Type*} [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  (b : OrthonormalBasis (Config D) ℂ H) (i : J)

@[expose] noncomputable def atSite : Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  (coord b).symm.toStarAlgHom.comp (place i)

theorem atSite_coord (m : Matrix (D i) (D i) ℂ) : coord b (atSite b i m) = placeM i m :=
  (coord b).apply_symm_apply _

theorem atSite_sum (m : Matrix (D i) (D i) ℂ) : atSite b i m = ∑ u, ∑ v, m u v • unitOp b i u v := by
  change (coord b).symm (placeM i m) = _
  simp only [placeM,map_sum,map_smul,unitOp]

theorem atSite_mem (m : Matrix (D i) (D i) ℂ) : atSite b i m ∈ algebra b {i} := by
  rw [atSite_sum]; apply (algebra b {i}).sum_mem; intro u _
  apply (algebra b {i}).sum_mem; intro v _; exact algebra_scale b (unit_inside b _ _ _) _

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [FiniteDimensional ℂ L] (c : OrthonormalBasis (D i) ℂ L)

/-- A site inclusion in a coordinate system fixed before diagonalizing h. -/
@[expose] noncomputable def embed : (L →L[ℂ] L) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  (atSite b i).comp (coord c).toStarAlgHom

theorem embed_mem (m : L →L[ℂ] L) : embed b i c m ∈ algebra b {i} :=
  atSite_mem b i (coord c m)

theorem embed_entry (m : L →L[ℂ] L) (x y : Config D) : coord b (embed b i c m) x y =
    if Function.update x i (y i) = y then coord c m (x i) (y i) else 0 := by
  change coord b (atSite b i (coord c m)) x y = _; rw [atSite_coord,place_entry]

variable {U : Type*} [Fintype U] [DecidableEq U]

@[expose] noncomputable def rotatedSite (u : OrthonormalBasis U ℂ L) :
    Matrix U U ℂ →⋆ₐ[ℂ] (H →L[ℂ] H) := (embed b i c).comp (coord u).symm.toStarAlgHom

theorem rotatedSite_mem (u : OrthonormalBasis U ℂ L) (m : Matrix U U ℂ) :
    rotatedSite b i c u m ∈ algebra b {i} := embed_mem b i c _

theorem rotatedSite_diag (u : OrthonormalBasis U ℂ L) (e : U → ℝ) :
    rotatedSite b i c u (Matrix.diagonal fun a => (e a:ℂ)) = embed b i c (spectral (lineProj u) e) := by
  rw [← coord_spectral u]
  change embed b i c ((coord u).symm (coord u _)) = _
  rw [(coord u).symm_apply_apply]

#print axioms atSite_sum
#print axioms embed_entry
#print axioms rotatedSite_diag
end Spin
end RTwo
