module

public import RotatedError

public section
namespace RTwo
open ROne
variable {J K H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : K → (H →L[ℂ] H)} {G : Geometry J (H →L[ℂ] H)} {B : Finset J → Subring (H →L[ℂ] H)}
  (net : Regions G B) (res : Resolution P) (e : K → J → ℝ)
  (site : ∀ j, siteH P e j ∈ B {j}) (pos : ∀ k j, 0 ≤ e k j)
  {Ω : Set (H →L[ℂ] H)} {F : Finset J → (H →L[ℂ] H)}

include net res in
/-- Functions of a local self-adjoint operator stay in its real local algebra.
No tensor factorization or spacing of positive eigenvalues is used here. -/
theorem region_calc {X : Finset J} (r : K → ℝ) (h : spectral P r ∈ B X) (u : ℝ → ℝ) :
    spectral P (fun k => u (r k)) ∈ B X := by
  let L := (ContinuousLinearMap.mul ℝ (H →L[ℂ] H) (spectral P r)).toLinearMap
  have eig (k : K) : L (P k) = r k • P k := spectral_col res k r
  exact invariant_sum L (fun x => x ∈ B X) (B X).zero_mem (fun a b => (B X).add_mem a b)
    (fun a c => net.scalar a c) (fun a => (B X).mul_mem h a) r P eig
    (by rw [res.full]; exact (B X).one_mem) u

include net site res in
theorem region_flags (j : J) : Resolution.flags P e j ∈ B {j} :=
  region_calc net res (fun k => e k j) (site j) flag

include net site pos in
theorem region_inverse (X : Finset J) : localInv P e X ∈ B X ∧ (res.joint e).good X ∈ B X := by
  have m : spectral P (boxEnergy e X) ∈ B X := by
    rw [← localH_spectral]; apply (B X).sum_mem; intro j hj
    exact net.mono (Finset.singleton_subset_iff.mpr hj) (site j)
  rw [vacuum_spectral res e pos]
  exact ⟨region_calc net res _ m Inv.inv,region_calc net res _ m (fun t => if t = 0 then 1 else 0)⟩

@[expose] noncomputable def eliminate (F : Finset J → (H →L[ℂ] H)) (X : Finset J) :=
  localSW res e X (F X)
@[expose] noncomputable def diagonalize (F : Finset J → (H →L[ℂ] H)) (X : Finset J) :=
  localDiag res e X (F X)

theorem stage_zero {X : Finset J} (h : F X = 0) :
    eliminate res e F X = 0 ∧ diagonalize res e F X = 0 := by
  simp [eliminate,diagonalize,localSW,localDiag,sw,eraseRect,rectangular,h]

include net pos site in
theorem stage_regions (a : FieldTerms B Ω F) (sym : ∀ z ∈ Ω, ∀ j, Commute z (siteH P e j)) :
    SkewTerms B Ω (eliminate res e F) ∧ FieldTerms B Ω (diagonalize res e F) := by
  have z := stage_zero res e a.mem.1
  have inside (X : Finset J) : eliminate res e F X ∈ B X ∧ diagonalize res e F X ∈ B X := by
    obtain ⟨invr,q⟩ := region_inverse net res e site pos X
    have v := a.mem.2 X
    have x := (B X).mul_mem ((B X).mul_mem invr v) q
    have y := (B X).mul_mem ((B X).mul_mem ((B X).sub_mem (B X).one_mem q) v) q
    exact ⟨(B X).sub_mem x (net.adj x),(B X).sub_mem v ((B X).add_mem y (net.adj y))⟩
  have c (u) (hu : u ∈ Ω) (X) := symmetry_term res e pos X (a.adj X)
    (fun j _ => sym u hu j) (a.sym u hu X)
  exact ⟨⟨⟨z.1,fun X => (inside X).1⟩,fun X => sw_skew _ _ _,fun u hu X => (c u hu X).1⟩,
    ⟨⟨z.2,fun X => (inside X).2⟩,fun X => eraseRect_self (a.adj X) _,fun u hu X => (c u hu X).2⟩⟩

include net site in
theorem disjoint_site (a : Supported B F) (X : Finset J) (j : J) (h : j ∉ X) :
    Commute (siteH P e j) (F X) := net.separated (site j) (a.2 X) (Finset.disjoint_singleton_left.mpr h)

include net site res in
theorem disjoint_flag (a : Supported B F) (X : Finset J) (j : J) (h : j ∉ X) :
    Commute (F X) (Resolution.flags P e j) :=
  net.separated (a.2 X) (region_flags net res e site j) (Finset.disjoint_singleton_right.mpr h)

#print axioms region_calc
#print axioms region_inverse
#print axioms stage_regions
#print axioms disjoint_flag
end RTwo
