module

public import HeatImage

public section
namespace RTwo
namespace Spin
open ROne Symm Thermal
variable {J H : Type*} [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [Nontrivial H] {g top V₀ J₀ : ℝ} {d k r₀ N : ℕ}
  {L : J → Type*} [∀ j, NormedAddCommGroup (L j)] [∀ j, InnerProductSpace ℂ (L j)]
  [∀ j, CompleteSpace (L j)] [∀ j, FiniteDimensional ℂ (L j)]

/-- The activity in the conclusion uses the single-site trace, not
an embedded trace on the many-body space. -/
@[expose] noncomputable def siteActivity (A Q : ∀ j, L j →L[ℂ] L j) (β : ℝ) (j : J) :=
  (Stats.tr (Q j*heat (A j) β)).re / (Stats.tr (1-Q j)).re

set_option maxHeartbeats 1200000 in
theorem heated_spin (hg : 0 < g) (gt : g ≤ top) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀) (hk : 1 ≤ k)
    (t q : ℝ) (small : |t| < strictRadius d k r₀ hg hV (sq_nonneg (N:ℝ)) hj top)
    (ρ : Distances J) (growth : ∀ i r, ((ρ.disk i r).card:ℝ) ≤ V₀*((r:ℝ)+1)^d)
    (dim : ∀ j, Module.finrank ℂ (L j) ≤ N)
    (b : OrthonormalBasis (Config D) ℂ H) (c : ∀ j, OrthonormalBasis (D j) ℂ (L j))
    (A Q : ∀ j, L j →L[ℂ] L j)
    (adj : ∀ j, star (A j) = A j) (sa : ∀ j, star (Q j) = Q j)
    (idem : ∀ j, Q j * Q j = Q j) (kernel : ∀ j, Q j ≠ 1)
    (lo : ∀ j x, g*form (Q j) x ≤ form (A j) x)
    (hi : ∀ j x, form (A j) x ≤ top*form (Q j) x)
    (F : ∀ S : Finset J, Block D S) (empty : F ∅ = 0) (self : ∀ S, star (F S) = F S)
    (range : ∀ S, F S ≠ 0 → ρ.size S ≤ r₀)
    (bound : ∀ i, (∑ S with i ∈ S, ‖terms b F S‖) ≤ J₀) :
    let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
    let K := normalPrice g V₀ d r₀ k J₀
    let h := fun j => embed b j (c j) (A j)
    let Q' := fun j => embed b j (c j) (Q j)
    PathPlus d k r₀ N hg hV hj top t q (geometry b ρ) (algebra b) h Q' (terms b F)
      (HeatData u V₀ top K t q N (geometry b ρ) (algebra b) h Q' (terms b F) (siteActivity A Q)) := by
  dsimp only
  choose u E he qe good bands using fun j => site_basis (adj j) (sa j) (idem j) (kernel j) hg (lo j) (hi j)
  let φ := fun j => rotatedSite b j (c j) (u j)
  have h : (fun j => ImageUnits.diag (φ j) (E j)) = fun j => embed b j (c j) (A j) := by
    funext j; rw [ImageUnits.diag]; exact (rotatedSite_diag b j (c j) (u j) (E j)).trans (congrArg _ (he j))
  have r : (fun j => ImageUnits.diag (φ j) (fun a => flag (E j a))) = fun j => embed b j (c j) (Q j) := by
    funext j; rw [ImageUnits.diag]; exact (rotatedSite_diag b j (c j) (u j) _).trans (congrArg _ (qe j).symm)
  have weight_eq : siteActivity A Q = activity E := by
    funext β j
    exact activity_trace E β j (u j)
      (fun a => (bands j a).elim (fun h => h.ge) (fun h => hg.le.trans h.1)) (he j) (qe j)
  rw [← h,← r,weight_eq]
  exact ImageUnits.heated_image hg gt hV hj hk t q small (geometry b ρ) (metric_growth b ρ hV growth)
    (algebra b) (region_laws b ρ) (region_reverse b ρ) (region_clock b) ρ.pos (algebra_all b)
    φ (fun j => rotatedSite_mem b j (c j) (u j)) (fun j => by rw [Fintype.card_fin]; exact dim j)
    E good bands (terms b F) (empty_term b F empty) (fun S => tensor_mem S b _)
    (fun S => tensor_adj S b _ (self S)) (range_terms b F ρ range) bound

#print axioms heated_spin
end Spin
end RTwo
