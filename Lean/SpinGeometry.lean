module

public import SpinAlgebra

public section
namespace RTwo
open ROne

/-- Integer distances on one finite system. There are no operator data here. -/
structure Distances (J : Type*) where
  dist : J → J → ℕ
  self : ∀ i, dist i i = 0
  pos : ∀ i j, i ≠ j → 0 < dist i j
  symm : ∀ i j, dist i j = dist j i
  tri : ∀ i j k, dist i k ≤ dist i j + dist j k

variable {J : Type*} [Fintype J]

@[expose] def Distances.disk (d : Distances J) (j : J) (r : ℕ) := Finset.univ.filter (fun k => d.dist j k ≤ r)

@[expose] def Distances.size (d : Distances J) (X : Finset J) := X.sup (fun j => X.sup (d.dist j))

theorem Distances.inside (d : Distances J) {i j : J} {r : ℕ} : j ∈ d.disk i r ↔ d.dist i j ≤ r := by
  simp [Distances.disk]

namespace Spin
variable {H : Type*} [DecidableEq J] {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  (b : OrthonormalBasis (Config D) ℂ H) (ρ : Distances J)

@[expose] noncomputable def geometry : Geometry J (H →L[ℂ] H) where
  d := ρ.dist
  refl := ρ.self
  symm := ρ.symm
  tri := ρ.tri
  loc i r := algebra b (ρ.disk i r)
  contain := by
    intro i j h k dist
    apply algebra_mono; intro t ht
    exact ρ.inside.mpr ((ρ.tri i j t).trans (Nat.add_le_add dist (ρ.inside.mp ht)))
  mono := by
    intro i p q h; apply algebra_mono; intro t ht; exact ρ.inside.mpr ((ρ.inside.mp ht).trans h)

theorem region_laws : Regions (geometry b ρ) (algebra b) where
  mono := algebra_mono b
  separated := fun h g d => algebra_separated b h g d
  adj := fun h => algebra_star b h
  scalar := fun h t => by rw [← Complex.coe_smul]; exact algebra_scale b h t
  closed := algebra_closed b
  toBall := fun h => algebra_mono b (fun _ hj => ρ.inside.mpr (h _ hj))

theorem region_reverse (j : J) (r : ℕ) : (geometry b ρ).loc j r ≤ algebra b (ball (geometry b ρ) j r) :=
  le_refl _

theorem region_clock {S : Finset J} {x : H →L[ℂ] H} (h : x ∈ algebra b S) : clock x ∈ algebra b S :=
  algebra_scale b h _

theorem metric_growth {V : ℝ} {d : ℕ} (hV : 0 ≤ V)
    (growth : ∀ i r, ((ρ.disk i r).card:ℝ) ≤ V*((r:ℝ)+1)^d) : Growth (geometry b ρ) V d :=
  ⟨hV,growth⟩

#print axioms region_laws
#print axioms metric_growth
end Spin
end RTwo
