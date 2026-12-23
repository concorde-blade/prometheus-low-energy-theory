module

public import BallRegions

public section
namespace RTwo
open ROne
variable {I J K₀ : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K₀] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [FiniteDimensional ℂ H]
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

variable {g V₀ m J₀ : ℝ}

@[expose] noncomputable def strictScale (d k r₀ : ℕ) (hg : 0 < g) (hV : 0 ≤ V₀)
    (hm : 0 ≤ m) (hj : 0 ≤ J₀) : Uniform :=
  meshScale d k hg hV hm (normalPrice_nonneg g V₀ d r₀ k hj) pulseRate_pos PulseGrid.timeBudget_pos.le

@[expose] noncomputable def strictRadius (d k r₀ : ℕ) (hg : 0 < g) (hV : 0 ≤ V₀)
    (hm : 0 ≤ m) (hj : 0 ≤ J₀) (top : ℝ) :=
  modelRadius (strictScale d k r₀ hg hV hm hj) V₀ top J₀ r₀

theorem strictRadius_pos (d k r₀ : ℕ) (hg : 0 < g) (hV : 0 ≤ V₀)
    (hm : 0 ≤ m) (hj : 0 ≤ J₀) (top : ℝ) : 0 < strictRadius d k r₀ hg hV hm hj top :=
  modelRadius_pos _ _ _ hj _

/-- Ordinary disjoint-commuting region algebras with on-site spectral data
and local lowering rows. No assumed spectral filter, propagation bound,
preliminary rotation, low-energy embedding or operator comparison. -/
theorem strict_model {d k r₀ : ℕ} {top : ℝ}
    (hg : 0 < g) (hV : 0 ≤ V₀) (hm : 0 ≤ m) (hk : 1 ≤ k) (t q : ℝ) (hl : 0 < |t|) (hj : 0 ≤ J₀)
    (hsmall : |t| < strictRadius d k r₀ hg hV hm hj top)
    (Gs : Geometry J (H →L[ℂ] H)) (gs : Growth Gs V₀ d)
    (B : Finset J → Subring (H →L[ℂ] H)) (regions : Regions Gs B)
    (restrict : ∀ j r, Gs.loc j r ≤ B (ball Gs j r))
    (imag : ∀ {X z}, z ∈ B X → clock z ∈ B X)
    (dist : ∀ i j, i ≠ j → 0 < Gs.d i j)
    {P : K₀ → (H →L[ℂ] H)} (res : Resolution P) (e : K₀ → J → ℝ)
    (site : ∀ j, siteH P e j ∈ B {j})
    (T : Finset J → (H →L[ℂ] H)) (empty : T ∅ = 0) (localT : ∀ X, T X ∈ B X)
    (self : ∀ X, star (T X) = T X) (range : ∀ X, T X ≠ 0 → extent Gs X ≤ r₀)
    (bound : ∀ i, (∑ X with i ∈ X, ‖T X‖) ≤ J₀)
    (gt : g ≤ top) (levels : ∀ k j, e k j = 0 ∨ g ≤ e k j ∧ e k j ≤ top)
    (full : ∀ x, x ∈ B Finset.univ)
    (C : I → (H →L[ℂ] H)) (center : I → J)
    (count : ∀ j, ((Finset.univ.filter fun i => center i = j).card : ℝ) ≤ m)
    (inside : ∀ i, C i ∈ B {center i})
    (sumC : ∀ j, ∑ i with center i = j, star (C i)*C i = Resolution.flags P e j)
    (ν : I → ℝ)
    (hν : ∀ i, g ≤ ν i) (hup : ∀ i, ν i ≤ top)
    (eigen : ∀ i, siteH P e (center i) * star (C i) = ν i • star (C i))
    (down : ∀ i, siteH P e (center i) * C i = 0)
    : modelOutcome (strictScale d k r₀ hg hV hm hj)
      V₀ top J₀ r₀ t q Gs B res e T self C center ν PulseGrid.window := by
  exact sampled_model (k:=k) (d:=d) (r₀:=r₀) PulseGrid.pointwise PulseGrid.normalized
    (fun _ h => PulseGrid.supported (le_trans (by norm_num) h.le)) PulseGrid.moment pulseRate_pos
    PulseGrid.timeBudget_pos.le hg hV hm hk t q hl hj hsmall Gs (regions_net regions restrict) gs B regions
    (fun h => exterior_of_mem regions (restrict _ _ h)) imag dist res e site T empty localT self range bound
    gt levels (regions_exhaust regions full) C center count (fun i => local_label regions (inside i))
    sumC ν hν hup eigen down

#print axioms strictRadius_pos
#print axioms strict_model
end RTwo
