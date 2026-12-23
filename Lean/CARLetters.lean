module

public import CARClifford

public section
namespace RTwo
namespace CAR
open Symm ImageUnits ROne
variable {J H : Type*} {D : J → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (ε : ∀ i, D i → Bool)

/-- The only inter-site relation on physical matrix units in this presentation.
Neither ordinary commutation nor a tensor-product structure is imposed. -/
@[expose] def Relations := ∀ i j, i ≠ j → ∀ a b c d,
  Swap (ε i a ^^ ε i b) (ε j c ^^ ε j d) (entry (φ i) a b) (entry (φ j) c d)

@[expose] def sites : Letters J (Op H) := fun i p x =>
  ∃ a b, p = (ε i a ^^ ε i b) ∧ x = entry (φ i) a b

theorem physical_graded (rel : Relations φ ε) : Graded (sites φ ε) := by
  rintro i j _ _ _ _ ne ⟨a,b,rfl,rfl⟩ ⟨c,d,rfl,rfl⟩; exact rel i j ne a b c d

theorem physical_star : Stable (sites φ ε) := by
  rintro i _ _ ⟨a,b,rfl,rfl⟩; exact ⟨b,a,Bool.xor_comm _ _,entry_adj _ _ _⟩

theorem physical_support (rel : Relations φ ε) : Support (even (sites φ ε)) :=
  supports (physical_graded φ ε rel) (physical_star φ ε)

theorem site_unit (i : J) (a b : D i) :
    Word (sites φ ε) {i} (ε i a ^^ ε i b) (entry (φ i) a b) :=
  .atom (Finset.mem_singleton_self i) ⟨a,b,rfl,rfl⟩

theorem site_projection (i : J) (a : D i) : proj (φ i) a ∈ even (sites φ ε) {i} := by
  have h := site_unit φ ε i a a; rw [Bool.xor_self] at h; exact h

theorem site_diagonal (i : J) (f : D i → ℝ) : diag (φ i) f ∈ even (sites φ ε) {i} := by
  rw [diag_spectral,spectral]; apply Subring.sum_mem; intro a _
  rw [← Complex.coe_smul]; exact Word.scale _ (even_iff.mp (site_projection φ ε i a))

variable {φ ε}

theorem Relations.offsite (rel : Relations φ ε) : OffSite φ := by
  intro i j h a b c
  have r := rel i j h a a b c
  change entry (φ i) a a * entry (φ j) b c = entry (φ j) b c * entry (φ i) a a
  simpa [Swap] using r

theorem Relations.remote (rel : Relations φ ε) {S : Finset J} {x : Op H}
    (hx : x ∈ even (sites φ ε) S) {i : J} (hi : i ∉ S) (a b : D i) :
    Commute x (entry (φ i) a b) :=
  disjoint_even (physical_graded φ ε rel) hx (site_unit φ ε i a b) (Finset.disjoint_singleton_right.mpr hi)

variable [Fintype J] [DecidableEq J]

theorem Relations.remote_cap (rel : Relations φ ε) {S : Finset J} {x : Op H}
    (hx : x ∈ capTop (even (sites φ ε)) S) {i : J} (hi : i ∉ S) (a b : D i) :
    Commute x (entry (φ i) a b) := by
  rw [capTop,ite_eq_right (show S ≠ Finset.univ from fun e => hi (e.symm ▸ Finset.mem_univ i))] at hx
  exact rel.remote hx hi a b

/-- The ordered reset is defined on the physical space itself. -/
theorem Relations.reset (rel : Relations φ ε) (E : ∀ i, D i → ℝ)
    (good : ∀ i, ∃ a, E i a = 0) (pos : ∀ i a, 0 ≤ E i a) :
    Mixing.Kraus (SiteReset.string φ E) (SiteReset.count E) (SiteReset.event φ E)
      (Thermal.corner (SiteReset.bad φ E) Finset.univ) :=
  SiteReset.reset_kraus φ E rel.offsite good pos

#print axioms physical_support
#print axioms Relations.offsite
#print axioms Relations.remote_cap
#print axioms Relations.reset
end CAR
end RTwo
