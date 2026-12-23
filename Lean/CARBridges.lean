module

public import CARSigns

public section
namespace RTwo
namespace CAR
open ROne Symm Spin ImageUnits Function
variable {J H : Type*} [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H} {ε : ∀ i, D i → Bool}

/-- A nonzero homogeneous word from the joint label y to the joint label x.
Its fermionic sign is immaterial, but the parity of the word is not. -/
@[expose] def Bridge (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (ε : ∀ i, D i → Bool)
    (x y : Config D) (M : Op H) :=
  (∃ p, Word (sites φ ε) Finset.univ p M) ∧ M ≠ 0 ∧ lines φ x * M = M ∧ M * lines φ y = M

omit [DecidableEq J] in
theorem line_even (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (ε : ∀ i, D i → Bool)
    (x : Config D) : Word (sites φ ε) Finset.univ false (lines φ x) := by
  have w (js : List J) : Word (sites φ ε) Finset.univ false (Product.fold (fun i => proj (φ i)) js x) := by
    induction js with
    | nil => exact .one
    | cons i js ih =>
      rw [Product.cons]; exact ((even_iff.mp (site_projection φ ε i (x i))).widen (Finset.subset_univ _)).mul ih
  exact w _

theorem Bridge.change (rel : Relations φ ε) {x y : Config D} {M : Op H} (m : Bridge φ ε x y M)
    (i : J) (a : D i) : Bridge φ ε (update x i a) y (entry (φ i) a (x i) * M) := by
  obtain ⟨⟨p,w⟩,nz,l,r⟩ := m
  let R := entry (φ i) a (x i)
  have left (j) : proj (φ j) (x j) * M = M := by
    calc
      _ = proj (φ j) (x j) * (lines φ x * M) := by rw [l]
      _ = M := by rw [← mul_assoc,hit φ rel.offsite,l]
  refine ⟨⟨_,((site_unit φ ε i a (x i)).widen (Finset.subset_univ _)).mul w⟩,?_,?_,by rw [mul_assoc,r]⟩
  · intro h; apply nz
    calc
      _ = (entry (φ i) (x i) a * R) * M := by rw [show entry (φ i) (x i) a * R = proj (φ i) (x i) from
        entry_mul _ _ _ _,left]
      _ = 0 := by rw [mul_assoc,show R * M = 0 from h,mul_zero]
  · apply Product.fold_fixed (fun j => proj (φ j)) (update x i a) (R * M)
    intro j; by_cases ne : j = i
    · subst j; rw [update_self,← mul_assoc]; exact congrArg (· * M) (entry_mul (φ i) a a (x i))
    · rw [update_of_ne ne,← mul_assoc,(rel.offsite j i ne (x j) a (x i)).eq,mul_assoc,left]

theorem bridge_exists [Nontrivial H] (rel : Relations φ ε) (x y : Config D) :
    ∃ M, Bridge φ ε x y M := by
  have h (S : Finset J) : ∃ M, Bridge φ ε (splice S x y) y M := by
    induction S using Finset.induction_on with
    | empty =>
      rw [show splice ∅ x y = y by funext i; simp [splice]]
      have a := (lines_resolution φ (compatible φ rel.offsite) y).proj y
      exact ⟨_,⟨_,line_even φ ε y⟩,nonzero φ rel.offsite y,a,a⟩
    | @insert i S _ ih =>
      obtain ⟨M,m⟩ := ih; rw [splice_insert]; exact ⟨_,m.change rel i (x i)⟩
  simpa only [show splice Finset.univ x y = x by funext i; simp [splice]] using h Finset.univ

#print axioms line_even
#print axioms Bridge.change
#print axioms bridge_exists
end CAR
end RTwo
