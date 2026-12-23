module

public import SpinGeometry

public section
namespace RTwo
namespace Spin
open ROne
variable {J H : Type*} [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  (b : OrthonormalBasis (Config D) ℂ H) (E : ∀ j, D j → ℝ)

@[expose] def levels (E : ∀ j, D j → ℝ) (x : Config D) (j : J) := E j (x j)

/-- Diagonal one-site matrix in its own eigenbasis. -/
@[expose] noncomputable def onSite (j : J) (f : D j → ℝ) := ∑ a : D j, f a • unitOp b j a a

theorem site_entry (j : J) (f : D j → ℝ) : coord b (onSite b j f) =
    Matrix.diagonal (fun x : Config D => (f (x j):ℂ)) := by
  rw [onSite,map_sum]; apply Matrix.ext; intro x y
  simp only [Matrix.sum_apply,coord_scalar,unit_coord,unit_diagonal,Matrix.smul_apply,
    Matrix.diagonal_apply]
  by_cases eq : x = y
  · subst y; simp
  · simp [eq]

theorem onSite_mem (j : J) (f : D j → ℝ) : onSite b j f ∈ algebra b {j} := by
  apply (algebra b {j}).sum_mem; intro i _
  rw [← Complex.coe_smul]; exact algebra_scale b (unit_inside b _ _ _) _

theorem site_eq (j : J) : siteH (lineProj b) (levels E) j = onSite b j (E j) := by
  apply (coord b).injective
  change coord b (siteH _ _ _) = coord b _
  rw [siteH,coord_spectral,site_entry]; rfl

theorem flag_eq (j : J) : Resolution.flags (lineProj b) (levels E) j =
    onSite b j (fun a => flag (E j a)) := by
  apply (coord b).injective
  change coord b (Resolution.flags _ _ _) = coord b _
  rw [Resolution.flags,coord_spectral,site_entry]; rfl

theorem local_eigen (j : J) (u v : D j) :
    siteH (lineProj b) (levels E) j * unitOp b j u v = E j u • unitOp b j u v := by
  apply (coord b).injective
  change coord b (_ * _) = coord b (_ • _)
  rw [site_eq,map_mul,coord_scalar,unit_coord,site_entry]
  apply Matrix.ext; intro x y
  rw [Matrix.diagonal_mul,Matrix.smul_apply,unit_reverse]
  split
  · rename_i h; rw [h.1,smul_eq_mul]
  · rw [mul_zero,smul_zero]

theorem bare_projection (j : J) : Resolution.flags (lineProj b) (levels E) j =
    ∑ u : {a : D j // 0 < E j a}, unitOp b j u.val u.val := by
  rw [flag_eq,onSite]
  simp only [flag,ite_smul,one_smul,zero_smul]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (p:=fun a => 0 < E j a) (by simp) (fun a => unitOp b j a a)

#print axioms site_eq
#print axioms local_eigen
#print axioms bare_projection
end Spin
end RTwo
