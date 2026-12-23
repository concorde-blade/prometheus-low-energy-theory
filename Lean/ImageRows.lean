module

public import ImageResolution

public section
namespace RTwo
namespace ImageUnits
open Spin ROne
variable {J H : Type*} [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (E : ∀ j, D j → ℝ)
  (far : Compatible φ) (x₀ : Config D)

/-- Normalized lowering units in any one-site coordinates. -/
@[expose] noncomputable def lower (i : Row E) :=
  rowScale E i.fst • entry (φ i.fst) i.snd.2.val i.snd.1.val

omit [Fintype J] [DecidableEq J] in
theorem lower_inside {G : Geometry J (H →L[ℂ] H)} {B : Finset J → Subring (H →L[ℂ] H)}
    (regions : Regions G B) (inside : ∀ i M, φ i M ∈ B {i}) (i : Row E) :
    lower φ E i ∈ B {center E i} := regions.scalar (inside i.fst _) _

include far x₀ in
theorem lower_down (i : Row E) : siteH (lines φ) (levels E) (center E i) * lower φ E i = 0 := by
  rw [line_h φ far x₀,lower,center,mul_smul_comm,diag_entry,i.snd.2.property,zero_smul,smul_zero]

include far x₀ in
theorem lower_up (i : Row E) : siteH (lines φ) (levels E) (center E i) * star (lower φ E i) =
    frequency E i • star (lower φ E i) := by
  rw [line_h φ far x₀,lower,center,star_smul,star_trivial,entry_adj,mul_smul_comm,diag_entry,frequency,smul_comm]

omit [Fintype J] [DecidableEq J] in
theorem lower_mass (j : J) (u : Excitation E j) (a : KernelLabel E j) :
    star (lower φ E ⟨j,u,a⟩) * lower φ E ⟨j,u,a⟩ =
    (rowScale E j * rowScale E j) • proj (φ j) u.val := by
  simp only [lower,proj,star_smul,star_trivial,entry_adj,smul_mul_assoc,mul_smul_comm,entry_mul,smul_smul]

include far x₀ in
theorem lower_frame (good : ∀ j, ∃ a, E j a = 0) (j : J) :
    (∑ i with center E i = j, star (lower φ E i)*lower φ E i) = Resolution.flags (lines φ) (levels E) j := by
  rw [Spin.row_sum,Fintype.sum_prod_type,line_q φ far x₀,flag_sum]
  apply Finset.sum_congr rfl; intro u _
  simp only [lower_mass,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,scale_square E good,one_smul]

#print axioms lower_inside
#print axioms lower_up
#print axioms lower_frame
end ImageUnits
end RTwo
