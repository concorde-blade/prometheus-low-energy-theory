module

public import ResetOutside

public section
namespace RTwo
namespace SiteReset
open Spin Symm Mixing Thermal ROne ImageUnits Stats
variable {J H : Type*} {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (E : ∀ j, D j → ℝ)
  (sep : OffSite φ)

theorem good_bad (j : J) (u : Excitation E j) : (1-bad φ E j)*proj (φ j) u.val = 0 := by
  rw [sub_mul,one_mul,bad,diag_spectral,spectral_col (resolve (φ j)),flag,ite_eq_left u.property,
    one_smul,sub_self]

theorem measurements (j : J) : Resolution (sector φ E j) := by
  have sp := resolve (φ j)
  refine ⟨sector_sum φ E j,?_,?_,?_⟩
  · intro o; cases o with
    | none => exact (free_proj φ E j).1
    | some u => exact sp.adj _
  · intro o; cases o with
    | none => exact (free_proj φ E j).2
    | some u => exact sp.proj _
  · intro a b ne
    cases a with
    | none => cases b with
      | none => exact (ne rfl).elim
      | some u => exact good_bad φ E j u
    | some u => cases b with
      | none =>
        have h := congrArg star (good_bad φ E j u)
        rw [star_mul,(free_proj φ E j).1,sp.adj,star_zero] at h; exact h
      | some v => exact sp.orth u.val v.val (fun h => ne (congrArg some (Subtype.ext h)))

include sep in
theorem split_comm (i j : J) (ne : i ≠ j) (x : Outcome E i) (y : Outcome E j) :
    Commute (sector φ E i x) (sector φ E j y) := by
  cases y with
  | none => exact sector_outside φ E sep ne x none PUnit.unit
  | some u => cases x with
    | none => exact (diagonal_outside φ E sep ne.symm u.val none PUnit.unit).symm
    | some v => exact sep i j ne v.val u.val u.val

variable [Fintype J] [DecidableEq J]
include sep

theorem event_resolution : Resolution (event φ E) :=
  Product.joint (sector φ E) (measurements φ E) (split_comm φ E sep) (fun _ => none)

omit [DecidableEq J] in
theorem event_hit (x : Pattern E) (j : J) : sector φ E j (x j) * event φ E x = event φ E x :=
  Product.cell_hit (sector φ E) (measurements φ E) (split_comm φ E sep) j x

theorem kernel_corner :
    star (corner (bad φ E) Finset.univ) = corner (bad φ E) Finset.univ ∧
    corner (bad φ E) Finset.univ * corner (bad φ E) Finset.univ = corner (bad φ E) Finset.univ :=
  ⟨(event_resolution φ E sep).adj (fun _ => none),(event_resolution φ E sep).proj (fun _ => none)⟩

/-- The actual product reset, with one trivial label at each good site.
OffSite is only the even-diagonal versus one-site matrix-unit condition. -/
theorem reset_kraus (good : ∀ j, ∃ z, E j z = 0) (nn : ∀ j a, 0 ≤ E j a) :
    Kraus (string φ E) (count E) (event φ E) (corner (bad φ E) Finset.univ) := by
  refine ⟨count_pos E good,(event_resolution φ E sep).full,?_,string_finish φ E sep good nn⟩
  intro x; simp only [string_start φ E sep,Finset.sum_const,Finset.card_univ,count_card,Nat.cast_smul_eq_nsmul]

#print axioms event_resolution
#print axioms kernel_corner
#print axioms reset_kraus
end SiteReset
end RTwo
