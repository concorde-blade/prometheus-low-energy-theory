module

public import ImageRows

public section
namespace RTwo
namespace ImageUnits
open Spin Function ROne
variable {J H : Type*} [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

/-- No condition on a pair of off-diagonal units on distinct sites. -/
@[expose] def OffSite := ∀ i j, i ≠ j → ∀ a b c, Commute (proj (φ i) a) (entry (φ j) b c)

omit [Fintype J] [DecidableEq J] in
theorem offsite_of_sites {G : Geometry J (H →L[ℂ] H)} {B : Finset J → Subring (H →L[ℂ] H)}
    (regions : Regions G B) (inside : ∀ i M, φ i M ∈ B {i}) : OffSite φ := by
  intro i j ne a b c; exact regions.separated (inside i _) (inside j _) (by simp [ne])

variable (sep : OffSite φ)
include sep
omit [Fintype J] [DecidableEq J] in
theorem compatible : Compatible φ := fun i j h a b => sep i j h a b b

omit [DecidableEq J] in
theorem hit (x : Config D) (i : J) : proj (φ i) (x i) * lines φ x = lines φ x :=
  Product.cell_hit _ (fun i => resolve (φ i)) (compatible φ sep) i x

theorem replace_zero (x : Config D) (i : J) (a : D i) (h : lines φ x = 0) :
    lines φ (update x i a) = 0 := by
  let y := update x i a
  let R := entry (φ i) (x i) a
  have fix (j : J) : proj (φ j) (x j) * (R * lines φ y) = R * lines φ y := by
    by_cases hji : j = i
    · subst j; rw [← mul_assoc]; exact congrArg (· * lines φ y) (entry_mul (φ i) (x i) (x i) a)
    · have ne : x j = y j := (update_of_ne hji _ _).symm
      rw [← mul_assoc,(sep j i hji (x j) (x i) a).eq,mul_assoc,ne,hit φ sep]
  have kill : lines φ x * (R * lines φ y) = R * lines φ y := Product.fold_fixed _ x _ fix _
  rw [h,zero_mul] at kill
  have hy := hit φ sep y i
  rw [show y i = a by simp [y]] at hy
  change lines φ y = 0
  calc
    _ = (entry (φ i) a (x i) * R) * lines φ y := by rw [show entry (φ i) a (x i) * R = proj (φ i) a from
          entry_mul _ _ _ _,hy]
    _ = 0 := by rw [mul_assoc,← kill,mul_zero]

theorem nonzero [Nontrivial H] (x : Config D) : lines φ x ≠ 0 := by
  intro h
  have all (z : Config D) (S : Finset J) : lines φ (splice S z x) = 0 := by
    induction S using Finset.induction_on with
    | empty => rw [show splice ∅ z x = x by funext i; simp [splice],h]
    | @insert i S _ ih => rw [splice_insert]; exact replace_zero φ sep _ _ _ ih
  have hz (z : Config D) : lines φ z = 0 := by
    have t := all z Finset.univ
    rwa [show splice Finset.univ z x = z by funext i; simp [splice]] at t
  have one := (lines_resolution φ (compatible φ sep) x).full
  rw [Finset.sum_eq_zero (fun z _ => hz z)] at one
  exact zero_ne_one one

#print axioms replace_zero
#print axioms nonzero
end ImageUnits
end RTwo
