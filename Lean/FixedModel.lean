module

public import FixedOutcome

public section
namespace RTwo
open ROne Symm
variable {I J K₀ : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K₀] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [FiniteDimensional ℂ H]
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

variable {g V₀ m J₀ : ℝ}

/-- Both parts of S2 for the same unitary, now retaining all termwise
symmetries preserving balls, all stages of the rotation, both inverses,
and the actual rows of the stopping certificate. -/
theorem fixed_model {d k r₀ : ℕ} {top : ℝ}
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
    : fixedOutcome (strictScale d k r₀ hg hV hm hj)
      V₀ top J₀ r₀ t q Gs B res e T self C center ν PulseGrid.window := by
  let u := strictScale d k r₀ hg hV hm hj
  let Γ := localGroup Gs (commonSet P e T)
  have h : |t| < modelRadius u V₀ top J₀ r₀ := hsmall
  have hs := within_threshold u V₀ top J₀ r₀ h
  have size := frame_contract center sumC (res.joint e).unitBound
  have ha := normalPrice_nonneg g V₀ d r₀ k hj
  have net := regions_net regions restrict
  have input (i : I) := local_label regions (inside i)
  obtain ⟨xs,D,E,len,first,paid,_,uni,sym,da,err,bl,reach,pd,pe,pf,eq⟩ := finite_normal regions gs res e
    site hg (fun a j => (levels a j).imp_right And.left) T empty localT self range bound hj k t (lt_min_iff.mp h).1
  have rot := bare_rotated uni q (da.add err).mem.1 eq
  have bounds := three_increments k hg hV hm ha pulseRate_pos PulseGrid.timeBudget_pos.le hl hs
    PulseGrid.pointwise PulseGrid.normalized PulseGrid.moment res e regions gs dist
    (fun h => exterior_of_mem regions (restrict _ _ h)) imag site da err pd pf pe center ν C input size down eigen
  have nonneg := mul_nonneg (by norm_num : (0:ℝ) ≤ 3) ha
  have hf (s : ℝ) (hz : 1 < |s|) := PulseGrid.supported (le_trans (by norm_num) hz.le)
  refine ⟨xs,D,E,da,err,len,first hk,paid,uni,sym,reach,bl,pd,pe,pf,rot,?_⟩
  exact fixed_increments u hk hl nonneg zero_lt_one (lt_min_iff.mp h).2 Gs net gs dist res e
    (site_projection regions res e site) gt levels (regions_exhaust regions full) le_rfl C center count input sumC
    (bareH P e T t q) (preUnit xs) (bare_adj res e T self t q) uni.1 uni.2 ν PulseGrid.window hν hup eigen down hf
    label (active D) (active (D+E)) (fun i => da.adj i.val) (fun i => (da.add err).adj i.val)
    (fun i => i.property) (active_inside regions da.mem) (active_inside regions (da.add err).mem)
    (fun i => bl i.val) (fun i => disjoint_flag regions res e site da.mem i.val)
    (active_contact pf) q rot bounds.1 bounds.2.1 bounds.2.2 Γ (fun _ s => s.2.1) (fun _ s => s.2.2)
    (fun _ s => s.1.1) (fun _ s => commute_bare s.1 t q) (fun S s => sym S s.1)

#print axioms fixed_model
end RTwo
